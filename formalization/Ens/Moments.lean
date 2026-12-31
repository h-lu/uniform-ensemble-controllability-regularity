module

public import Ens.Vertical

/-! Low vertical moments imply annihilation of functions polyanalytic near a containing disk. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff Real ComplexConjugate
variable {Q U : Set ℂ} {n q h j : ℕ} {f g : ℂ → ℂ} {R : ℝ}

theorem rec_congr (ho : IsOpen U) (hQ : Q ⊆ U) (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g)
    (h : EqOn f g U) : record Q q f = record Q q g := by
  funext j v
  ext z : 1
  rw [rec_apply hf,rec_apply hg]
  have he : f =ᶠ[𝓝 z.val] g := (ho.eventually_mem (hQ z.property)).mono fun _ hx => h hx
  unfold realPartial
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j.val).self_of_nhds]

abbrev RecDual (Q : Set ℂ) (q : ℕ) := Record Q q →L[ℂ] ℂ

def Moments (h : ℕ) (L : RecDual Q q) : Prop :=
  ∀ j < h, ∀ P : Polynomial ℂ, L (record Q q (vp j * ev P)) = 0

variable [CompactSpace Q] {L : RecDual Q q}

theorem Moments.holo (hL : Moments h L) (hj : j < h) (hR : 0 < R) (hQ : Q ⊆ ball 0 R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hs : ContDiff ℝ ∞ f) :
    L (record Q q (vp j * f)) = 0 := by
  obtain ⟨P,hP⟩ := taylor_record (isCompact_iff_compactSpace.mpr inferInstance)
    hR hQ hf (smooth_nat hs q)
  have ht := L.continuous.continuousAt.tendsto.comp
    ((recConv_const Q (smooth_nat (vp_smooth j) q)).mul hP).tendsto
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (hL j hj (P n)).symm))

theorem Moments.polyanalytic (hL : Moments h L) (hR : 0 < R) (hQ : Q ⊆ ball 0 R)
    (ho : IsOpen U) (hu : closedBall 0 R ⊆ U) (hf : ContDiff ℝ ∞ f)
    (h0 : EqOn (dbJ h f) 0 U) : L (record Q q f) = 0 := by
  induction h generalizing f with
  | zero =>
    rw [rec_congr ho (hQ.trans (ball_subset_closedBall.trans hu)) (smooth_nat hf q)
      (show ContDiff ℝ q (0 : ℂ → ℂ) from contDiff_const) h0,rec_zero,map_zero]
  | succ h ih =>
    have hd := dbJ_inf hf h
    have hh : DifferentiableOn ℂ (dbJ h f) U := by
      intro z hz
      rw [dbJ_succ] at h0
      exact ((db_CR (hd.differentiable (by simp) z)).mp (h0 hz)).differentiableWithinAt
    let A := kappa^h * h.factorial
    have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ kappa_ne)
      (by exact_mod_cast Nat.factorial_ne_zero h)
    let g := vp h * dbJ h f
    have hg : ContDiff ℝ ∞ g := (vp_smooth h).mul hd
    have hz : L (record Q q g) = 0 := hL.holo (Nat.lt_succ_self _) hR hQ (hh.mono hu) hd
    have hk : ContDiff ℝ ∞ (A⁻¹ • g) := hg.const_smul A⁻¹
    have he : EqOn (dbJ h (f - A⁻¹ • g)) 0 U := by
      intro z hz
      rw [dbJ_minus (smooth_nat hf h) (smooth_nat hk h),dbJ_const _ (smooth_nat hg h),
        Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
      have h1 : dbJ h g z = A * dbJ h f z := by
        have h2 := dbJ_mul_holo ho (smooth_nat (vp_smooth h) h).contDiffOn hh le_rfl hz
        simp only [dbJ_vp] at h2
        exact h2
      rw [h1,inv_mul_cancel_left₀ hA,sub_self]
    have hu' := ih (f := f - A⁻¹ • g) (fun i hi => hL i (by omega)) (hf.sub hk) he
    rw [rec_sub Q (smooth_nat hf q) (smooth_nat hk q),rec_smul _ (smooth_nat hg q),map_sub,
      map_smul,hz,smul_zero,sub_zero] at hu'
    exact hu'


omit [CompactSpace Q] in
theorem mem_on_compact {E F : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {K : Set E} {a : E → F} (ha : ContinuousOn a K) (hc : IsCompact K)
    (p : ℝ≥0∞) : MemLp a p (μ.restrict K) := by
  have _ : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ha
  refine MemLp.of_bound (ha.aestronglyMeasurable hc.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx using hC x hx

theorem Moments.estimate {T : Set ℂ} (hL : Moments h L) (hq : q < h)
    (hR : 0 < R) (hQ : Q ⊆ ball 0 R) (hc : IsCompact T) (hT : closedBall 0 (R+2) ⊆ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f →
      ‖L (record Q q f)‖ ≤ C * (eLpNorm (dbJ h f) 3 (volume.restrict T)).toReal := by
  cases h with
  | zero => omega
  | succ n =>
    have hQ' := hQ.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (show R ≤ R+2 by linarith)))
    obtain ⟨C,hC,h⟩ := rec_kernelInv_bound n (Nat.le_of_lt_succ hq) hQ'
    refine ⟨‖L‖ * C,by positivity,fun f hf => ?_⟩
    let b : ContDiffBump (0:ℂ) := ⟨R+1,R+2,by linarith,by linarith⟩
    let g := fun z => (b z:ℂ) * dbJ (n+1) f z
    have h1 := dbJ_inf hf (n+1)
    have hg : ContDiff ℝ ∞ g := (ofRealCLM.contDiff.comp b.contDiff).mul h1
    have hs : tsupport g ⊆ closedBall 0 (R+2) :=
      tsupport_mul_subset_left.trans ((tsupport_comp_subset (g := Complex.ofReal) ofReal_zero
        b).trans b.tsupport_eq.subset)
    have hg' : HasCompactSupport g :=
      (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _) hs
    have hi := kernelInv_smooth n hg hg'
    have he : EqOn (dbJ (n+1) (f - kernelInv n g)) 0 (ball 0 (R+1)) := by
      intro z hz
      rw [dbJ_minus (smooth_nat hf _) (smooth_nat hi _),dbJ_kernelInv n hg hg',Pi.sub_apply]
      simp [g,b.one_of_mem_closedBall (ball_subset_closedBall hz)]
    have h0 := hL.polyanalytic (f := f - kernelInv n g) hR hQ isOpen_ball
      (closedBall_subset_ball (by linarith : R < R+1)) (hf.sub hi) he
    rw [rec_sub Q (smooth_nat hf q) (smooth_nat hi q),map_sub,sub_eq_zero] at h0
    have h2 : eLpNorm g 3 volume ≤ eLpNorm (dbJ (n+1) f) 3 (volume.restrict T) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hc.measurableSet.nullMeasurableSet]
      refine eLpNorm_mono_ae hg.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ T
      · rw [indicator_of_mem hz]
        unfold g
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
      · rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport g from fun hx => hz (hT (hs hx))),norm_zero]
        exact norm_nonneg _
    rw [h0,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((h g hg hs).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
        (mem_on_compact h1.continuous.continuousOn hc _).eLpNorm_lt_top.ne h2) hC)) (norm_nonneg _))

end Ensemble

