module

public import Ens.Lipschitz

/-! Necessity in Theorem B. No assumption on spectral projections is used in this direction. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric

theorem poly_bound_finset (t : Finset (Fin m → Polynomial ℂ)) (j : Fin m) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ t, ∀ z : ℂ, ‖z‖ ≤ R → ‖(p j).eval z‖ ≤ C := by
  let S := fun p : Fin m → Polynomial ℂ => (fun z => ‖(p j).eval z‖) '' closedBall 0 R
  have hb : BddAbove (⋃ p ∈ (t : Set _), S p) :=
    t.finite_toSet.bddAbove_biUnion.mpr fun p _ => (isCompact_closedBall (0 : ℂ) R).bddAbove_image
      (p j).differentiable.continuous.norm.continuousOn
  obtain ⟨C,hC⟩ := hb
  refine ⟨max C 0, le_max_right _ _, fun p hp z hz => le_max_of_le_left (hC ?_)⟩
  exact mem_iUnion₂.mpr ⟨p,hp,z,by simpa [mem_closedBall] using hz,rfl⟩

variable [CompactSpace X]

theorem level_subset_eval (ι : K →+* ℂ) (A : C(X,Mat K n n))
    {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
    (hD : ∀ x, D x = (A x).map ι) (hc : Controllable D B)
    (j : Fin m) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ level ι A m η ⊆ evalSet D B j M := by
  have hp : 0 < η / 4 := by positivity
  obtain ⟨t,ht⟩ := finite_BL_approx hc hp
  obtain ⟨C,hC,htC⟩ := poly_bound_finset t j ‖act D‖
  refine ⟨C / (η / 4), by positivity, ?_⟩
  rintro z ⟨_,hm,hs⟩
  obtain ⟨ℓ,hℓ,he⟩ := saturated_extracts ι A hD hc hm j
  obtain ⟨f,hf,hgt⟩ := separation_lower ι A hs hℓ he.ne_zero hη
  obtain ⟨p,hp',hpf⟩ := ht f hf
  have hz := eigen_norm_le (he.eigen hc) he.ne_zero
  have hg : ‖ℓ (generate D B p)‖ ≤ C := by
    rw [he p]
    exact htC p hp' z hz
  have hh := (ℓ.le_opNorm (f - generate D B p)).trans
    (mul_le_mul_of_nonneg_left hpf.le (norm_nonneg _))
  rw [map_sub] at hh
  have hbound : ‖ℓ‖ ≤ C / (η/4) := by
    rw [le_div_iff₀ hp]
    linarith [norm_sub_norm_le (ℓ f) (ℓ (generate D B p))]
  exact (evalSet_iff _ _ _ (by positivity) z).mpr ⟨ℓ,hbound,he⟩

theorem level_necessary (ι : K →+* ℂ) (A : C(X,Mat K n n))
    {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
    (hD : ∀ x, D x = (A x).map ι) (hc : Controllable D B) (hm : 0 < m) :
    ∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ := by
  intro η hη
  obtain ⟨M,hM,hsub⟩ := level_subset_eval ι A hD hc ⟨0,hm⟩ hη
  exact planar_of_evalSet hc hM hsub

/-- Forward implication of B, for either scalar field, without semisimplicity. -/
theorem necessary_B (X : Type u) [MetricSpace X] [CompactSpace X] (n m : ℕ) (hm : 0 < m) :
    BothFields fun K _ ι isReal => ∀ A : C(X, Mat K n n),
      minInputs A ≤ m →
        maxMultiplicity ι A ≤ m ∧
        (∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ) ∧
        (isReal → RealSpectrumRank ι A m) := by
  constructor
  · intro A h
    obtain ⟨B,hB⟩ := (minInputs_le_iff A hm).mp h
    exact ⟨(lower_real A).trans h,
      level_necessary _ _ (cmatrix_apply A) ((controllable_cmatrix_iff A B).mpr hB) hm,
      fun _ => realSpectrumRank_of_minInputs A hm h⟩
  · intro A h
    obtain ⟨B,hB⟩ := (minInputs_le_iff A hm).mp h
    exact ⟨(lower_complex A).trans h,
      level_necessary (RingHom.id ℂ) A (fun x => rfl) hB hm, False.elim⟩

end Ensemble

