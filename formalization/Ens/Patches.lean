module

public import Ens.KernelFrame

/-! Finite closed covers of the boundary and residual tests on compact chart pieces. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

variable {T : Type*} [MetricSpace T] {K : Type} [RCLike K]
  {k m n d j : ℕ} {ε δ : ℝ}

inductive Patches (d : ℕ) : Set T → Prop
  | one {S : Set T} (hc : IsCompact S) (h : Fits S d) : Patches d S
  | union {S V : Set T} (h : Patches d S) (g : Patches d V) : Patches d (S ∪ V)

theorem patches_I : Patches 0 ends := by
  have h (x : I) : Patches 0 ({x} : Set I) := .one isCompact_singleton fits_subsingleton
  simpa [ends] using (h 1).union (h 0)

theorem patches_box : Patches 1 rim := by
  have h (x : I) : Patches 1 {p : Box | p.1 = x} := by
    apply Patches.one (isClosed_eq continuous_fst continuous_const).isCompact
    obtain ⟨e,he,hi⟩ := fits_I
    exact ⟨fun p => e p.val.2, he.comp continuous_subtype_val.snd,fun p q h =>
      Subtype.ext (Prod.ext ((show p.val.1 = x from p.property).trans
        (show q.val.1 = x from q.property).symm) (hi h))⟩
  have g (x : I) : Patches 1 {p : Box | p.2 = x} := by
    apply Patches.one (isClosed_eq continuous_snd continuous_const).isCompact
    obtain ⟨e,he,hi⟩ := fits_I
    exact ⟨fun p => e p.val.1, he.comp continuous_subtype_val.fst,fun p q h =>
      Subtype.ext (Prod.ext (hi h) ((show p.val.2 = x from p.property).trans
        (show q.val.2 = x from q.property).symm))⟩
  exact ((h 0).union (h 1)).union ((g 0).union (g 1))

theorem Fits.mono {S V : Set T} (h : Fits S d) (hsub : V ⊆ S) : Fits V d := by
  obtain ⟨e,hc,hi⟩ := h
  exact ⟨e ∘ Set.inclusion hsub,hc.comp (continuous_subtype_val.subtype_mk _),
    hi.comp (Set.inclusion_injective _)⟩

theorem Patches.combine {S : Set T} {Y : Type*} [TopologicalSpace Y] {P : Y → T → Prop}
    {f : T → Fin m → ℂ} (hs : Patches d S) (hf : Continuous f) (he : ∀ t ∈ S, f t ≠ 0)
    (h : ∀ V ⊆ S, IsCompact V → Fits V d → ∀ i, (∀ t ∈ V, f t i ≠ 0) →
      ∀ᶠ y in residual Y, ∀ t ∈ V, P y t) : ∀ᶠ y in residual Y, ∀ t ∈ S, P y t := by
  induction hs with
  | union h₁ h₂ ih₁ ih₂ =>
    filter_upwards [ih₁ (fun t ht => he t (Or.inl ht)) (fun V hv =>
        h V (hv.trans subset_union_left)),
      ih₂ (fun t ht => he t (Or.inr ht)) (fun V hv => h V (hv.trans subset_union_right))]
      with y ha hb t ht
    exact ht.elim (ha t) (hb t)
  | @one S hc hs =>
    obtain ⟨δ,hd,hh⟩ := Primary.compact_lower hc (fun i => (continuous_apply i).comp hf)
      (fun t ht => Function.ne_iff.mp (he _ ht))
    let W (i : Fin m) := S ∩ {t | δ ≤ ‖f t i‖}
    have hw : ∀ᶠ y in residual Y, ∀ i, ∀ t ∈ W i, P y t :=
      eventually_countable_forall.mpr fun i => h _ inter_subset_left
        (hc.inter_right (isClosed_le continuous_const ((continuous_apply i).comp hf).norm))
        (hs.mono inter_subset_left) i (fun t ht => norm_pos_iff.mp (hd.trans_le ht.2))
    filter_upwards [hw] with y hy t ht
    obtain ⟨i,hi⟩ := hh t ht
    exact hy i t ⟨ht,hi.le⟩

end Selection
end Ensemble

