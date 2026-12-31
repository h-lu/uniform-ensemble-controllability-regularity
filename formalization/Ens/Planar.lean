module

public import Ens.NoDisk
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Connected complements via the maximum modulus principle. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric

theorem complex_rank_gt : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

theorem component_frontier {U : Set ℂ} (ho : IsOpen U) (x : ℂ) :
    frontier (connectedComponentIn U x) ⊆ Uᶜ := by
  intro z hz hzU
  rw [frontier, ho.connectedComponentIn.interior_eq] at hz
  obtain ⟨w,hw,hx⟩ := mem_closure_iff.mp hz.1 _ ho.connectedComponentIn
    (mem_connectedComponentIn hzU)
  apply hz.2
  rw [connectedComponentIn_eq hx, ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hzU

theorem component_hits_sphere {U : Set ℂ} {x : ℂ} (hx : x ∈ U)
    (hu : ¬ Bornology.IsBounded (connectedComponentIn U x)) {R : ℝ} (hR : dist x 0 ≤ R) :
    (connectedComponentIn U x ∩ sphere 0 R).Nonempty := by
  have h : ¬ connectedComponentIn U x ⊆ closedBall 0 R :=
    fun hsub => hu (isBounded_closedBall.subset hsub)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h
  have hd : R ≤ dist y 0 := (not_le.mp hy').le
  obtain ⟨z,hz,he⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hx) hy (continuous_id.dist continuous_const).continuousOn
      (show R ∈ Icc (dist x 0) (dist y 0) from ⟨hR,hd⟩)
  exact ⟨z,hz,he⟩

theorem preconnected_compl_of_unbounded_components {S : Set ℂ} (hb : Bornology.IsBounded S)
    (hu : ∀ x ∈ Sᶜ, ¬Bornology.IsBounded (connectedComponentIn Sᶜ x)) :
    IsPreconnected Sᶜ := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall 0
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  let R := max (r+1) (max (dist x 0) (dist y 0))
  have hxR : dist x 0 ≤ R := le_max_of_le_right (le_max_left _ _)
  have hyR : dist y 0 ≤ R := le_max_of_le_right (le_max_right _ _)
  have hrR : r < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have ht : IsConnected (sphere (0:ℂ) R) :=
    isConnected_sphere complex_rank_gt _ ((dist_nonneg).trans hxR)
  have hsub : sphere 0 R ⊆ Sᶜ := by
    intro z hz hzs
    exact hrR.not_ge ((mem_sphere.mp hz).ge.trans (mem_closedBall.mp (hr hzs)))
  obtain ⟨a,ha,ha'⟩ := component_hits_sphere hx (hu x hx) hxR
  obtain ⟨b,hb,hb'⟩ := component_hits_sphere hy (hu y hy) hyR
  have hab := ht.isPreconnected.subset_connectedComponentIn ha' hsub hb'
  have he : connectedComponentIn Sᶜ x = connectedComponentIn Sᶜ y :=
    (connectedComponentIn_eq ha).trans ((connectedComponentIn_eq hab).trans
      (connectedComponentIn_eq hb).symm)
  refine ⟨_, connectedComponentIn_subset _ x, mem_connectedComponentIn hx, ?_,
    isPreconnected_connectedComponentIn⟩
  rw [he]
  exact mem_connectedComponentIn hy

theorem planar_subset {S K : Set ℂ} (hi : interior S = ∅) (hc : IsPreconnected Sᶜ) (hs : K ⊆ S) :
    interior K = ∅ ∧ IsConnected Kᶜ := by
  have hd : closure Sᶜ = univ := by rw [closure_compl, hi, compl_empty]
  have hn : Sᶜ.Nonempty := by
    by_contra! h
    rw [h, closure_empty] at hd
    exact empty_ne_univ hd
  exact ⟨subset_empty_iff.mp ((interior_mono hs).trans hi.subset),
    (show IsConnected Sᶜ from ⟨hn,hc⟩).subset_closure (compl_subset_compl.mpr hs)
      (by rw [hd]; exact subset_univ _)⟩

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X] {D : C(X, Mat ℂ n n)} {B : C(X, Mat ℂ n m)}

theorem evalSet_compl (D : C(X, Mat ℂ n n)) (B : C(X, Mat ℂ n m)) (j : Fin m) (M : ℝ) :
    IsPreconnected (evalSet D B j M)ᶜ := by
  apply preconnected_compl_of_unbounded_components (evalSet_bound D B j M)
  intro z hz hb
  apply hz
  intro p
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (Polynomial.differentiable (p j)).diffContOnCl _ (subset_closure (mem_connectedComponentIn hz))
  intro w hw
  have h := component_frontier (evalSet_closed D B j M).isOpen_compl z hw
  rw [compl_compl] at h
  exact h p

theorem planar_of_evalSet (hc : Controllable D B) {j : Fin m} {M : ℝ} (hM : 0 ≤ M)
    {S : Set ℂ} (hs : S ⊆ evalSet D B j M) :
    interior S = ∅ ∧ IsConnected Sᶜ :=
  planar_subset (evalSet_no_interior hc j hM) (evalSet_compl _ _ _ _) hs

end Ensemble

