module

public import Ens.TopJet

/-! Passing tested differential expressions to local limits, including the Lipschitz endpoint. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
variable {U K : Set ℂ} {f g : ℂ → ℂ} {a : ℂ} {r α : ℝ} {q s k j : ℕ}

def SmallJets (q : ℕ) (K : Set ℂ) (u : ℕ → ℂ → ℂ) : Prop :=
  ∀ k ≤ q, Tendsto (fun n => areaNorm K (dbJ k (u n))) atTop (𝓝 0)

theorem compact_test_bound {L : ℝ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hf : ∀ x ∈ K, ‖f x‖ ≤ L) (hs : tsupport f ⊆ K) :
    ‖∫ x, f x * g x‖ ≤ L * areaNorm K g := by
  have h0 (x) (hx : x ∉ K) : f x * g x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) hx),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,areaNorm,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.integrableOn_compact hK).norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf x hx) (norm_nonneg _)

theorem contDiff_of_compact_test (ho : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hs : tsupport f ⊆ U) : ContDiff ℝ k f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (ho.mem_nhds hx)
  · have hv : x ∈ (tsupport f)ᶜ := mt (fun h => hs h) hx
    exact contDiffAt_const.congr_of_eventuallyEq
      (((isClosed_tsupport f).isOpen_compl.eventually_mem hv).mono
        fun _ h => image_eq_zero_of_notMem_tsupport h)

/-- Orders up to q pass to the limit by the given area norm. One more derivative
passes if the test coefficient at the top order is Lipschitz. -/
theorem last_test_bound {u : ℕ → ℂ → ℂ} (ho : IsOpen U) (hr : 0 < r)
    (hU : closedBall a r ⊆ U) (hf : Continuous f) (hs : tsupport f ⊆ closedBall a (r/2))
    (he : α = 1 → ∃ L, LipschitzOnWith L f (closedBall a r))
    (hg : ∀ n, ContDiffOn ℝ s (u n) U)
    (hu : SmallJets q (closedBall a r) u) (hj : j ≤ s)
    (hq : j ≤ q + if α = 1 then 1 else 0) :
    Tendsto (fun n => ∫ z, f z * dbJ j (u n) z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  by_cases hh : j ≤ q
  · have hk := isCompact_closedBall a r
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
    have h := (hu _ hh).const_mul C
    rw [mul_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      compact_test_bound hk (((dbJ_smooth (k := 0) (j := j) ho (hg n)
        (by omega)).continuousOn).mono hU) hC
          (hs.trans (closedBall_subset_closedBall (by linarith)))) h
  have ha : α = 1 := by by_contra h; rw [ite_eq_right h] at hq; omega
  rw [ite_eq_left ha] at hq
  obtain ⟨L,hL⟩ := he ha
  have h := (hu q le_rfl).const_mul (L:ℝ)
  rw [mul_zero] at h
  rw [show j = q+1 by omega]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [dbJ_succ]
  exact endpoint_db_bound hr hU ho hf hs hL (by
    simpa only [Nat.cast_one] using dbJ_smooth (k := 1) (j := q) ho (hg n) (by omega))


theorem tested_limit {u : ℕ → ℂ → ℂ} (h : CoeffPatch U K) (hr : 0 < r)
    (hK : closedBall a r ⊆ K) (hf : JetCoeff U K k α f)
    (hs : tsupport f ⊆ closedBall a (r/2)) (hg : ∀ n, ContDiffOn ℝ s (u n) U)
    (hu : SmallJets q (closedBall a r) u) (hj : j ≤ s)
    (hq : j ≤ k + q + if α = 1 then 1 else 0) :
    Tendsto (fun n => ∫ z, f z * dbJ j (u n) z) atTop (𝓝 0) := by
  let l := min j k
  have hl : l ≤ k := min_le_right _ _
  have hl' : l ≤ j := min_le_left _ _
  have hU := hK.trans h.sub
  have hfu := hs.trans ((closedBall_subset_closedBall (by linarith : r/2 ≤ r)).trans hU)
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall a _).of_isClosed_subset (isClosed_tsupport _) hs
  have hf' := contDiff_of_compact_test h.opened hf.1 hfu
  have hfl : ∀ n, (∫ z, f z * dbJ j (u n) z) =
      (-1:ℂ)^l * ∫ z, dbJ l f z * dbJ (j-l) (u n) z := by
    intro n
    have h1 : dbJ j (u n) = dbJ l (dbJ (j-l) (u n)) := by
      rw [← dbJ_add,Nat.add_sub_of_le hl']
    rw [h1]
    exact integral_dbJ h.opened (hf'.of_le (by exact_mod_cast hl))
      (dbJ_smooth h.opened (hg n) (by omega)) hfc hfu
  have he (ha : α = 1) : ∃ L, LipschitzOnWith L (dbJ l f) (closedBall a r) := by
    obtain ⟨L,hL⟩ := (hf.jet h (j := l) (k := 0) (by omega)).2 ha
    exact ⟨L,hL.mono hK⟩
  have hd := (dbJ_global (j := l) (n := 0) hf' (by omega)).continuous
  have hb : j-l ≤ q + if α = 1 then 1 else 0 := by unfold l; omega
  have ht := (last_test_bound h.opened hr hU hd ((tsupport_dbJ l f).trans hs) he hg hu
    (by omega : j-l ≤ s) hb).const_mul ((-1:ℂ)^l)
  rw [mul_zero] at ht
  simp_rw [hfl]
  exact ht

end Ensemble

