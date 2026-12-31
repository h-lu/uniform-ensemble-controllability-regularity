module

public import Ens.Avoid

/-! Rectangular boundary data and relative extension. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

def ends : Set I := {0,1}

theorem ends_finite : ends.Finite := (finite_singleton _).insert _

@[simp] theorem zero_in_ends : (0:I) ∈ ends := by simp [ends]
@[simp] theorem one_in_ends : (1:I) ∈ ends := by simp [ends]

def rim : Set Box := {p | p.1 ∈ ends} ∪ {p | p.2 ∈ ends}

theorem rim_closed : IsClosed rim := (ends_finite.isClosed.preimage continuous_fst).union
  (ends_finite.isClosed.preimage continuous_snd)

theorem left_rim (t : I) : ((0:I),t) ∈ rim := Or.inl zero_in_ends
theorem right_rim (t : I) : ((1:I),t) ∈ rim := Or.inl one_in_ends
theorem bottom_rim (s : I) : (s,(0:I)) ∈ rim := Or.inr zero_in_ends
theorem top_rim (s : I) : (s,(1:I)) ∈ rim := Or.inr one_in_ends

theorem rim_cases {P : Box → Prop} (l : ∀ t, P (0,t)) (r : ∀ t, P (1,t))
    (b : ∀ s, P (s,0)) (u : ∀ s, P (s,1)) (p) (hp : p ∈ rim) : P p := by
  obtain ⟨s,t⟩ := p
  change (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1) at hp
  rcases hp with (rfl|rfl)|(rfl|rfl)
  · exact l _
  · exact r _
  · exact b _
  · exact u _

section
variable {Y : Type*} [TopologicalSpace Y] {g h l r : C(I,Y)} {f : Box → Y}

theorem cont_ends {S : Type*} [TopologicalSpace S] {y : S → I} (hy : Continuous y)
    {f : S → Y} (h₀ : ContinuousOn f {p | y p = 0}) (h₁ : ContinuousOn f {p | y p = 1}) :
    ContinuousOn f {p | y p ∈ ends} :=
  h₀.union_of_isClosed h₁ (isClosed_eq hy continuous_const) (isClosed_eq hy continuous_const)

structure Edges (g h l r : C(I,Y)) (f : Box → Y) : Prop where
  left : ∀ t, f (0,t) = g t
  right : ∀ t, f (1,t) = h t
  bottom : ∀ s, f (s,0) = l s
  top : ∀ s, f (s,1) = r s

theorem Edges.cont (H : Edges g h l r f) : ContinuousOn f rim := by
  refine ContinuousOn.union_of_isClosed (cont_ends continuous_fst ?_ ?_)
    (cont_ends continuous_snd ?_ ?_) (ends_finite.isClosed.preimage continuous_fst)
    (ends_finite.isClosed.preimage continuous_snd)
  · apply (g.continuous.comp continuous_snd).continuousOn.congr
    rintro ⟨s,t⟩ (hs : s = 0)
    subst s
    exact H.left t
  · apply (h.continuous.comp continuous_snd).continuousOn.congr
    rintro ⟨s,t⟩ (hs : s = 1)
    subst s
    exact H.right t
  · apply (l.continuous.comp continuous_fst).continuousOn.congr
    rintro ⟨s,t⟩ (ht : t = 0)
    subst t
    exact H.bottom s
  · apply (r.continuous.comp continuous_fst).continuousOn.congr
    rintro ⟨s,t⟩ (ht : t = 1)
    subst t
    exact H.top s

theorem Edges.maps (H : Edges g h l r f) {A : Set Y} (hg : ∀ t, g t ∈ A)
    (hh : ∀ t, h t ∈ A) (hl : ∀ t, l t ∈ A) (hr : ∀ t, r t ∈ A) : MapsTo f rim A :=
  fun p hp => rim_cases (P := fun p => f p ∈ A)
    (fun t => H.left t ▸ hg t) (fun t => H.right t ▸ hh t)
    (fun s => H.bottom s ▸ hl s) (fun s => H.top s ▸ hr s) p hp

theorem Edges.congr (H : Edges g h l r f) {u : Box → Y} (he : EqOn u f rim) :
    Edges g h l r u :=
  ⟨fun t => (he (left_rim t)).trans (H.left t),fun t => (he (right_rim t)).trans (H.right t),
   fun s => (he (bottom_rim s)).trans (H.bottom s),fun s => (he (top_rim s)).trans (H.top s)⟩

theorem edges (h₁ : g 0 = l 0) (h₂ : g 1 = r 0) (h₃ : h 0 = l 1) (h₄ : h 1 = r 1) :
    ∃ f, Edges g h l r f := by
  let f (p : Box) := if p.1 = 0 then g p.2 else if p.1 = 1 then h p.2
    else if p.2 = 0 then l p.1 else r p.1
  refine ⟨f,by simp [f],by simp [f],fun s => ?_,fun s => ?_⟩
  · by_cases h : s = 0
    · simp [h,f,h₁]
    by_cases h' : s = 1 <;> simp [f,h,h',h₃]
  · by_cases h : s = 0
    · simp [h,f,h₂]
    by_cases h' : s = 1 <;> simp [f,h,h',h₄]

end

theorem ends_cases {P : I → Prop} (h₀ : P 0) (h₁ : P 1) (t : I) (h : t ∈ ends) : P t := by
  change t = 0 ∨ t = 1 at h
  rcases h with rfl|rfl
  · exact h₀
  · exact h₁


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set E} {a b e : E} {ε : ℝ}

def pairData (a b : E) (t : I) := if t = 0 then a else b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem pairData_zero (a b : E) : pairData a b 0 = a := by simp [pairData]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem pairData_one (a b : E) : pairData a b 1 = b := by simp [pairData]

theorem canMove_univ {S Y : Type*} [TopologicalSpace S] [MetricSpace Y] :
    CanMove S (univ : Set Y) := fun f _ he => ⟨f,fun _ => ⟨mem_univ _,by simpa⟩⟩

theorem ThinBy.path (h : ThinBy 1 A) (hc : IsClosed A)
    (ha : a ∈ Aᶜ) (hb : b ∈ Aᶜ) : ∃ g : C(I,E), g 0 = a ∧ g 1 = b ∧ ∀ t, g t ∈ Aᶜ := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨f,hf⟩ := extend_on ends_finite.isClosed (ends_finite.continuousOn (pairData a b))
  have h₀ := (hf zero_in_ends).trans (pairData_zero ..)
  have h₁ := (hf one_in_ends).trans (pairData_one ..)
  obtain ⟨g,hg,hg'⟩ := (h.canMove fits_I).relative hc.isOpen_compl ends_finite.isCompact f
    (fun t ht => ends_cases (P := fun t => f t ∈ Aᶜ) (by rw [h₀]; exact ha) (by rw [h₁]; exact hb) t ht)
    zero_lt_one
  exact ⟨g,(hg zero_in_ends).trans h₀,(hg one_in_ends).trans h₁,
    fun t => (hg' t).1⟩

theorem CanMove.path_ball (h : CanMove I Aᶜ) (hc : IsClosed A) (he : 0 < ε)
    (ha : a ∈ ball e ε ∩ Aᶜ) (hb : b ∈ ball e ε ∩ Aᶜ) :
    ∃ g : C(I,E), g 0 = a ∧ g 1 = b ∧ ∀ t, g t ∈ ball e ε ∩ Aᶜ := by
  let := FiniteDimensional.completeSpace ℝ E
  have hh : MapsTo (pairData a b) ends (ball e ε ∩ Aᶜ) := fun t ht =>
    ends_cases (P := fun t => pairData a b t ∈ ball e ε ∩ Aᶜ) (by simpa using ha) (by simpa using hb) t ht
  obtain ⟨g,hg,hg'⟩ := h.relative_ball hc.isOpen_compl ends_finite.isCompact
    (ends_finite.continuousOn (pairData a b)) (fun _ h => (hh h).2) he
    (a := e) (fun _ h => (hh h).1)
  exact ⟨g,(hg zero_in_ends).trans (pairData_zero ..),(hg one_in_ends).trans (pairData_one ..),hg'⟩

theorem complex_path {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ g : C(I,ℂ), g 0 = c ∧ g 1 = d ∧ ∀ t, g t ≠ 0 :=
  ThinBy.path (A := {(0:ℂ)}) ⟨0,⊥,by simp,by simp⟩ isClosed_singleton hc hd

section
variable [NormedSpace ℂ E] {g h : C(I,E)}

theorem CanMove.fills (h : CanMove Box Aᶜ) (hc : IsClosed A) (he : 0 < ε) (e : E) :
    Fillable False (ball e ε ∩ Aᶜ) := by
  let := FiniteDimensional.completeSpace ℝ E
  intro a b c d g h' hg hh
  have hc' : c = 1 := hg.scale.2 id
  have hd' : d = 1 := hh.scale.2 id
  subst c d
  have h₁ : g 1 = b := by simpa using hg.dst
  have h₂ : h' 1 = b := by simpa using hh.dst
  obtain ⟨u,hu⟩ := edges (l := ContinuousMap.const _ a) (r := ContinuousMap.const _ b)
    hg.src h₁ hh.src h₂
  have hm := hu.maps hg.mem hh.mem (fun _ => hg.src ▸ hg.mem 0) (fun _ => h₁ ▸ hg.mem 1)
  obtain ⟨F,hF,hF'⟩ := h.relative_ball hc.isOpen_compl rim_closed.isCompact
    hu.cont (fun _ h => (hm h).2) he (a := e) (fun _ h => (hm h).1)
  have hf := hu.congr hF
  exact ⟨ContinuousMap.const _ 1,F,fun _ => allowed_one _,rfl,rfl,hf.bottom,fun s => by
    simp [hf.top],hf.left,hf.right,hF'⟩

end

end Selection
end Ensemble

