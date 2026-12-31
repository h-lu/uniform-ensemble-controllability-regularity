module

public import Ens.Paths

/-! Continuous families of vertical paths connect two horizontal choices. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval
open scoped ComplexConjugate
namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Prop}
  {A : Set E} {a b : E} {c d : ℂ} {g h : C(I,E)}

variable {P Q R : ℂ → Set E} {l r x y u v : ℝ} {S : Set ℝ}

abbrev Row (l r : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc l r,E)

def pt (x y : ℝ) : ℂ := ⟨x,y⟩

@[fun_prop] theorem pt_cont {T : Type*} [TopologicalSpace T] {f g : T → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => pt (f t) (g t) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

def Open (P : ℂ → Set E) := IsOpen {p : ℂ × E | p.2 ∈ P p.1}

def OnRow {l r : ℝ} (P : ℂ → Set E) (y : ℝ) (f : Row l r E) :=
  ∀ x : Icc l r, f x ∈ P (pt x y)

omit [NormedSpace ℂ E] in
theorem Open.row (h : Open P) (l r : ℝ) : OpenGraph (OnRow (l := l) (r := r) P) := by
  unfold OpenGraph OnRow
  apply Primary.all_open
  exact IsOpen.preimage ((pt_cont (continuous_subtype_val.comp continuous_snd)
    continuous_fst.fst).prodMk (continuous_fst.snd.eval continuous_snd)) h

omit [NormedSpace ℂ E] in
theorem Open.horiz (h : Open P) (y) : OpenGraph (fun x v => v ∈ P (pt x y)) :=
  IsOpen.preimage ((pt_cont continuous_fst continuous_const).prodMk continuous_snd) h

theorem make_row (hl : l ≤ r) (hP : Open P) (hQ : Open Q) (hpq : ∀ z, P z ⊆ Q z)
    (hne : ∀ z, (P z).Nonempty) (hst : ∀ z, Stable κ (P z))
    (hc : ∀ z, ∀ a ∈ P z, ∀ b ∈ P z, Connects κ (Q z) a b) (y : ℝ) :
    ∃ f : Row l r E, OnRow Q y f := by
  refine trace_line hl (hP.horiz y) (hQ.horiz y) (fun _ _ h => hpq _ h) dense_univ ?_
    (fun _ _ => hne _)
  intro x _ _ a b ha hb
  obtain ⟨c,g,h⟩ := hc _ a ha b hb
  exact ⟨g,h.src,fun s hs => by rw [h.dst]; exact hst _ b hs c h.scale,h.mem⟩

def IsRoute (κ : Prop) (P : ℂ → Set E) (y) (f g : ℝ → E) (x : ℝ) (p : Code κ E) :=
  ∀ t, path (f x) (g x) p t ∈ P (pt x y)

theorem Open.route (hP : Open P) {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (κ y) : OpenGraph (IsRoute κ P y f g) := by
  unfold OpenGraph IsRoute
  apply Primary.all_open
  exact IsOpen.preimage ((pt_cont continuous_fst.fst continuous_const).prodMk
    (path_cont (hf.comp continuous_fst.fst) (hg.comp continuous_fst.fst)
      continuous_fst.snd continuous_snd)) hP

theorem route_line (hl : l ≤ r) (hQ : Open Q)
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ x ∈ Icc l r, Connects κ (Q (pt x y)) (f x) (g x)) (hd : Dense S)
    (hs : ∀ x ∈ S, Fillable κ (Q (pt x y))) :
    ∃ h : Row l r (Code κ E), ∀ x : Icc l r, IsRoute κ Q y f g x (h x) := by
  have ho := hQ.route hf hg κ y
  refine trace_line hl ho ho (fun _ _ => id) hd ?_ (fun x hx => (hc _ hx).code)
  intro x hx _ p q hp hq
  obtain ⟨γ,h0,h1,h⟩ := (hs x hx).connect (a := f x) (b := g x) hp hq
  exact ⟨γ,h0,fun _ h => by rwa [h1],h⟩


theorem join_rows (hl : l ≤ r) (hR : Open R) (hst : ∀ z, Stable κ (Q z))
    (hc : ∀ z, ∀ a ∈ Q z, ∀ b ∈ Q z, Connects κ (R z) a b)
    (hd : Dense {x | Fillable κ (R (pt x y))}) :
    Link (OnRow (l := l) (r := r) Q) (OnRow R) y := by
  intro f g hf hg
  have he (x) (hx : x ∈ Icc l r) :
      Connects κ (R (pt x y)) ((f ∘ projIcc l r hl) x) ((g ∘ projIcc l r hl) x) := by
    rw [Function.comp_apply,Function.comp_apply,projIcc_of_mem hl hx]
    exact hc _ _ (hf ⟨x,hx⟩) _ (hg ⟨x,hx⟩)
  obtain ⟨h,hh⟩ := route_line hl hR (f.continuous.comp continuous_projIcc)
    (g.continuous.comp continuous_projIcc) he hd (fun _ h => h)
  let F (p : I × Icc l r) := path (f p.2) (g p.2) (h p.2) p.1
  have hF : Continuous F := path_cont (f.continuous.comp continuous_snd)
    (g.continuous.comp continuous_snd) (h.continuous.comp continuous_snd) continuous_fst
  let γ := (⟨F,hF⟩ : C(I × Icc l r,E)).curry
  have hv (t x) : γ t x = path (f x) (g x) (h x) t := rfl
  refine ⟨γ,ContinuousMap.ext (fun x => by rw [hv,path_zero]),fun s hs x => ?_,fun i x => ?_⟩
  · rw [hv,path_one]
    exact hst _ _ (hs x) _ (h x).1.property
  · rw [hv]
    simpa only [Function.comp_apply,projIcc_val] using hh x i

structure Scheme (κ : Prop) (P Q R : ℂ → Set E) : Prop where
  first : Open P
  middle : Open Q
  last : Open R
  incl : ∀ z, P z ⊆ Q z
  incl' : ∀ z, Q z ⊆ R z
  nonempty : ∀ z, (P z).Nonempty
  stable : ∀ z, Stable κ (P z)
  stable' : ∀ z, Stable κ (Q z)
  path : ∀ z, ∀ a ∈ P z, ∀ b ∈ P z, Connects κ (Q z) a b
  path' : ∀ z, ∀ a ∈ Q z, ∀ b ∈ Q z, Connects κ (R z) a b
  fills : Dense {y | Dense {x | Fillable κ (R (pt x y))}}

theorem Scheme.rectangle (h : Scheme κ P Q R) (hl : l ≤ r) (hu : u ≤ v)
    {f : Row l r E} (hf : OnRow Q u f) :
    ∃ H : C(ℂ,E), (∀ x : ℝ, H (pt x u) = f (projIcc l r hl x)) ∧
      ∀ z : ℂ, z.re ∈ Icc l r → z.im ∈ Icc u v → H z ∈ R z := by
  obtain ⟨g,hg,hg'⟩ := line hu (h.middle.row l r) (h.last.row l r)
    (fun _ _ h' x => h.incl' _ (h' x)) h.fills
    (fun y hy _ => join_rows hl h.last h.stable' h.path' hy)
    (fun y _ => make_row hl h.first h.middle h.incl h.nonempty h.stable h.path y) hf
  let H : C(ℂ,E) := ⟨fun z => g z.im (projIcc l r hl z.re),
    (g.continuous.comp Complex.continuous_im).eval (continuous_projIcc.comp Complex.continuous_re)⟩
  refine ⟨H,fun x => congrArg (fun F : Row l r E => F (projIcc l r hl x)) hg,
    fun z hz hy => ?_⟩
  change g z.im (projIcc l r hl z.re) ∈ _
  rw [projIcc_of_mem hl hz]
  exact hg' z.im hy ⟨z.re,hz⟩

end Selection
end Ensemble
