module

public import Ens.Kernel

/-! Area integrability of the kernel powers on bounded sets. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff Real
variable {R : ℝ} {x y z : ℂ} {n b : ℕ}

theorem conjugate_three : ENNReal.HolderConjugate (3/2) 3 := by
  rw [ENNReal.holderConjugate_iff]
  have hh : (3/2:ℝ≥0∞) ≠ 0 := by norm_num
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_inv,
    ENNReal.toReal_div,ENNReal.toReal_inv]
  norm_num

theorem ck_meas (n b : ℕ) : Measurable (ck n b) := by unfold ck; fun_prop

theorem ck_memLp (n b : ℕ) (R : ℝ) :
    MemLp (ck n b) (3/2) (volume.restrict (closedBall 0 R)) := by
  let t := (3/2:ℝ≥0∞).toReal
  let M := |R| + 1
  have hM : 0 < M := by unfold M; positivity
  have ht : t = 3/2 := by unfold t; rw [ENNReal.toReal_div]; norm_num
  have hm : AEStronglyMeasurable (fun z => ‖ck n b z‖ ^ t) volume :=
    ((ck_meas n b).norm.pow_const t).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff (ck_meas n b).aestronglyMeasurable (by norm_num) (by finiteness)]
  have h : IntegrableOn (fun z => ‖ck n b z‖ ^ t) (ball 0 M) := by
    refine integrableOn_ball_of_norm_le_rpow (C := (M^n)^t) (α := t)
      (by rw [finrank_real_complex]; norm_num) (by rw [finrank_real_complex,ht]; norm_num) ?_ hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : ‖z‖ ≤ M := by simpa only [dist_zero_right] using (mem_ball.mp hz).le
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_ck,Real.mul_rpow (by positivity)
      (by positivity),Real.inv_rpow (norm_nonneg _),Real.rpow_neg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz' _)
        ENNReal.toReal_nonneg) (by positivity)
  exact h.mono_set (closedBall_subset_ball (by unfold M; linarith [le_abs_self R]))

theorem ck_local (n b : ℕ) : LocallyIntegrable (ck n b) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  have _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact ((ck_memLp n b R).mono_measure (Measure.restrict_mono hR le_rfl)).integrable
    conjugate_three.one_le


def cTransform (n b : ℕ) (g : ℂ → ℂ) : ℂ → ℂ :=
  convolution (ck n b) g (ContinuousLinearMap.mul ℝ ℂ) volume

theorem cTransform_apply (n b : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    cTransform n b g z = ∫ w, ck n b w * g (z-w) := rfl

theorem cTransform_swap (n b : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    cTransform n b g z = ∫ w, ck n b (z-w) * g w :=
  convolution_eq_swap (ContinuousLinearMap.mul ℝ ℂ)

variable {g : ℂ → ℂ}

theorem cTransform_smooth (n b : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (cTransform n b g) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) (ck_local n b) hg

theorem cTransform_integrable (n b : ℕ) (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    Integrable (fun w => ck n b (z-w) * g w) :=
  (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) (ck_local n b) hg z).integrable_swap

theorem cTransform_bound (n b : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ), MemLp g 3 volume → tsupport g ⊆ closedBall 0 R →
      ∀ x ∈ closedBall (0:ℂ) R, ‖cTransform n b g x‖ ≤ C * (eLpNorm g 3).toReal := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let k := (closedBall (0:ℂ) (R+R)).indicator (ck n b)
  have hk : MemLp k (3/2) volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr (ck_memLp n b _)
  have ht : eLpNorm k (3/2) volume ≠ ⊤ := hk.eLpNorm_lt_top.ne
  have _ := conjugate_three
  refine ⟨(‖L‖ₑ * eLpNorm k (3/2)).toReal,ENNReal.toReal_nonneg,fun g hg hs x hx => ?_⟩
  have he : cTransform n b g x = convolution k g L volume x := by
    rw [cTransform_swap,convolution_eq_swap]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change ck n b (x-y) * g y = k (x-y) * g y
    by_cases hy : y ∈ tsupport g
    · have ha := hs hy
      rw [mem_closedBall,dist_zero_right] at hx ha
      have hxy : x-y ∈ closedBall (0:ℂ) (R+R) := by
        rw [mem_closedBall,dist_zero_right]
        exact (norm_sub_le _ _).trans (add_le_add hx ha)
      simp only [k,indicator_of_mem hxy]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,mul_zero]
  have h := eNorm_convolution_le L (p := 3/2) (q := 3)
    hk.aestronglyMeasurable hg.aestronglyMeasurable x
  rw [he,← ENNReal.toReal_mul,← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by finiteness) ht) hg.eLpNorm_lt_top.ne) h

end Ensemble

