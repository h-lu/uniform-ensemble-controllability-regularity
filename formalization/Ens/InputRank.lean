module

public import Ens.Rows

/-! Changing a constant input without changing its column space. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

theorem regular_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (s : ℕ) (α : ℝ) (b : F) :
    Regular S s α (fun _ => b) := by
  refine ⟨univ,isOpen_univ,subset_univ _,fun _ => b,fun _ => rfl,contDiffOn_const,
    fun _ x _ => ⟨univ,isOpen_univ,mem_univ x,Subset.rfl,0,?_⟩⟩
  intro y _ z _
  suffices iteratedFDeriv ℝ s (fun _ : E => b) y = iteratedFDeriv ℝ s (fun _ : E => b) z by
    rw [this,edist_self]
    exact zero_le
  by_cases h : s = 0
  · subst s
    ext v
    simp only [iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne h]
    rfl

def inputSpace (D : Mat K n m) := LinearMap.range (Matrix.toEuclideanLin D)

theorem basis_matrix (D : Mat K n m) :
    ∃ B : Mat K n D.rank, inputSpace B = inputSpace D ∧
      Function.Injective (Matrix.toEuclideanLin B) := by
  let e := LinearEquiv.ofFinrankEq (R := K) (Vec K D.rank) (inputSpace D)
    ((finrank_euclideanSpace_fin).trans (rank_eq_finrank D))
  let L := (inputSpace D).subtype.comp e.toLinearMap
  refine ⟨Matrix.toEuclideanLin.symm L,?_⟩
  unfold inputSpace
  rw [LinearEquiv.apply_symm_apply]
  refine ⟨?_,(inputSpace D).subtype_injective.comp e.injective⟩
  rw [show L = _ from rfl,LinearMap.range_comp_of_range_eq_top _ e.range,Submodule.range_subtype]
  rfl

variable [CompactSpace X]

theorem controllable_const_mono {l : ℕ} (A : C(X,Mat K n n)) {B : Mat K n m} {D : Mat K n l}
    (h : Controllable A (ContinuousMap.const X B)) (hle : inputSpace B ≤ inputSpace D) :
    Controllable A (ContinuousMap.const X D) := by
  refine controllable_mono A _ h ((krylov_le_iff A _).mpr fun k v => ?_)
  obtain ⟨w,hw⟩ := hle (show Matrix.toEuclideanLin B v ∈ inputSpace B from ⟨v,rfl⟩)
  have hEq : input (ContinuousMap.const X B) v = input (ContinuousMap.const X D) w :=
    ContinuousMap.ext fun _ => hw.symm
  rw [orbit,hEq]
  exact orbit_mem A _ k w

theorem reduce_constant_input (A : C(X,Mat K n n)) (D : Mat K n m)
    (hc : Controllable A (ContinuousMap.const X D)) :
    ∃ B : Mat K n D.rank, Controllable A (ContinuousMap.const X B) := by
  obtain ⟨B,hB,_⟩ := basis_matrix D
  exact ⟨B,controllable_const_mono A hc hB.ge⟩

end Ensemble

