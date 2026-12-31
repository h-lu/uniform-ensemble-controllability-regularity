module

public import Ens.CriticalPath
public import Ens.UseChoice

/-! A disk of choices from paths, strict fillings and a fixed real trace. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

variable {Γ Λ : Set (X × ℂ)} {ρ : Prop} {x : X} {M : ℝ}

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

variable {u v : Col L m} {c : Jet L} {i : Fin m}

variable {F Z Y : Set ℂ} {U : ℂ → Col L m} {B₀ B₁ B₂ : Tuple X n m}

open Ensemble.Selection

variable {Y : Type*} [MetricSpace Y] {S H W : Set Y} {d : ℕ}
  {R : ColumnsBasis D Γ ρ z k} {J : Ground K ρ}

open unitInterval

variable [NeZero L]

def choices (D : C(X,Square n)) (Γ) (B : Tuple X n m) (L : ℕ) [NeZero L] (ε) (z) :=
  {u : Col L m | Choice D Γ B ε z u}

theorem strict_point (h : Setting D Γ ρ L m) (hr : RankAt D Γ z B)
    (hk : width D Γ z < m) (he : 0 < ε) : (choices D Γ B L ε z).Nonempty := by
  obtain ⟨u,_,hu,hu'⟩ := point_direction h.forget (fun h => h.elim) groundComplex
    (fun h => h.elim) hr hk
  exact ⟨u,hu,B,by simpa,hu'⟩

theorem real_trace (h : Setting D Γ True L m) (hB : Fixed True _ B)
    (hr : ∀ z, RankAt D Γ z B) (hk : ∀ x : ℝ, width D Γ x < m)
    (he : 0 < ε) (r : ℝ) (hr' : 0 ≤ r) :
    ∃ g : Row (-r) r (Col L m), OnRow (choices D Γ B L ε) 0 g ∧ ∀ x, star (g x) = g x := by
  let E := {u : Col L m // Fixed True _ u}
  let P (x : ℝ) (u : E) := Choice D Γ B ε x u.val
  have ho : OpenGraph P := (choice_open h B ε).preimage
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hz (x : ℝ) : Fixed True _ (x:ℂ) := fun _ => Complex.conj_ofReal _
  have hn x : ∃ u : E, P x u := by
    obtain ⟨u,hu,hne,hu'⟩ := point_direction h (hz x) groundReal hB (hr _) (hk x)
    exact ⟨⟨u,hu⟩,hne,B,by simpa,hu'⟩
  have hl x : Link P P x := by
    intro u v hu hv
    obtain ⟨g,c,h₀,h₁,hc,hg⟩ := strict_connect h (hz x) groundReal he hB (hr _) (hk x)
      u.property v.property hu hv
    let f : C(I,E) := ⟨fun t => ⟨g t,(hg t).1⟩,g.continuous.subtype_mk _⟩
    refine ⟨f,Subtype.ext h₀,fun y hy => ?_,fun t => (hg t).2⟩
    change Choice D Γ B ε y (g 1)
    rw [h₁]
    exact Choice.scale hy hc
  obtain ⟨g,hg⟩ := trace_line (neg_le_self hr') ho ho (fun _ _ => id) dense_univ
    (fun x _ _ => hl x) (fun x _ => hn x)
  exact ⟨⟨_,continuous_subtype_val.comp g.continuous⟩,fun x => hg x,fun x => (g x).property trivial⟩

theorem of_scheme (h : Setting D Γ ρ L m) (hB : Fixed ρ _ B)
    (hr : ∀ z, RankAt D Γ z B) (hk : ρ → ∀ x : ℝ, width D Γ x < m)
    {α β : ℝ} (he : 0 < β)
    (hS : Scheme True (choices D Γ B L α) (choices D Γ B L β) (choices D Γ B L ε)) :
    Selectable D Γ ρ L B (disc D) ε := by
  by_cases hρ : ρ
  · obtain ⟨g,hg,hg'⟩ := real_trace (D := D) (Γ := Γ) (L := L)
      ⟨h.compact,h.sub,fun _ => h.drift hρ,fun _ => h.sym hρ,h.positive,h.inputs,h.size,h.reg,h.enough⟩
      (fun _ => hB hρ) hr (hk hρ) he _ (norm_nonneg (act D))
    obtain ⟨f,hf,hf'⟩ := hS.reflect _ (norm_nonneg (act D)) g hg hg' (fun z a ha => by
      have h' := Choice.reflect ha h hB hρ
      rwa [starRingEnd_self_apply] at h')
    exact ⟨f,f.continuous,fun _ z _ => hf z,hf'⟩
  obtain ⟨f,hf⟩ := hS.global _ (norm_nonneg (act D))
  exact ⟨f,f.continuous,fun r => (hρ r).elim,hf⟩

theorem choice_fills (h : Setting D Γ ρ L m) (hr : ∀ z, RankAt D Γ z B)
    (he : 0 < ε) (hs : Slim D Γ m) :
    Dense {y | Dense {x | Fillable True (choices D Γ B L ε (pt x y))}} :=
  dense_lines (P := fun z => Fillable True (choices D Γ B L ε z))
    (hs.mono fun z hz => strict_fill h he (hr z) hz)

theorem stable_choices : Stable True (choices D Γ B L ε z) :=
  fun _ h _ hc => Choice.scale h hc.1

theorem strict_selectable (h : Setting D Γ ρ L m) (hB : Fixed ρ _ B)
    (hr : ∀ z, RankAt D Γ z B) (hk : ∀ z, width D Γ z < m)
    (he : 0 < ε) : Selectable D Γ ρ L B (disc D) ε := by
  have ho : Selection.Open (choices D Γ B L ε) := choice_open h B ε
  have hp : ∀ z, ∀ u ∈ choices D Γ B L ε z, ∀ v ∈ choices D Γ B L ε z,
      Connects True (choices D Γ B L ε z) u v :=
    fun z _ hu _ hv => strict_path h he (hr z) (hk z) hu hv
  exact of_scheme h hB hr (fun _ x => hk x) he
    (α := ε) ⟨ho,ho,ho,fun _ => Subset.rfl,fun _ => Subset.rfl,fun z =>
      strict_point h (hr z) (hk z) he,fun _ => stable_choices,fun _ => stable_choices,
      hp,hp,choice_fills h hr he (Eventually.of_forall hk)⟩

end Primary
end Ensemble

