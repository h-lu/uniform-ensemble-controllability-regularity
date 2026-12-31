module

public import Ens.Inset
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lp estimate by probability kernels and the real two-dimensional Jacobian. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
  {Q : Set ℂ} {j k q d m : ℕ} {p : ℝ≥0∞} {φ : ℂ → ℝ} {z x c : ℂ} {r t : ℝ}

namespace Inset
variable (D : Inset Q) (n : ℕ)

theorem weight_reverse (y : ℂ) : (∫ x in interior Q, D.weight n x y) ≤ 4 := by
  let w := fun x : ℂ => D.kernel n (gap n • D.c - y + x)
  have he (x : ℂ) : D.weight n x y = w (ratio n • x) := by
    unfold weight center w
    congr 1
    abel
  have hc : Continuous w := (D.bump n).continuous_normed.comp (continuous_const.add continuous_id)
  have hs : HasCompactSupport w :=
    (D.bump n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.addLeft _)
  have h : (∫ x, w x) = 1 :=
    (integral_add_left_eq_self (D.kernel n) (gap n • D.c-y)).trans (D.bump n).integral_normed
  simp_rw [he]
  have hr := ratio_pos n
  refine (setIntegral_le_integral (Continuous.integrable_of_hasCompactSupport
    (hc.comp (continuous_const.smul continuous_id)) (hs.comp_smul hr.ne'))
      (Eventually.of_forall fun x => show 0 ≤ w (ratio n • x) from (D.bump n).nonneg_normed _)).trans ?_
  change (∫ x : ℂ, w (ratio n • x)) ≤ 4
  rw [Measure.integral_comp_smul_of_nonneg volume w _ (hR := hr.le),h,Complex.finrank_real_complex,
    smul_eq_mul,mul_one,← one_div,div_le_iff₀ (by positivity)]
  nlinarith [(ratio_bounds n).1]

theorem weight_fubini (g : ℂ → ℝ) (hg : IntegrableOn g (interior Q)) :
    let μ := volume.restrict (interior Q)
    Integrable (Function.uncurry fun x y => D.weight n x y * g y) (μ.prod μ) := by
  let μ := volume.restrict (interior Q)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.rect.finite.ne
  have h : Integrable g μ := hg
  have hb : ∃ C, ∀ x, ‖D.kernel n x‖ ≤ C :=
    (D.bump n).hasCompactSupport_normed.exists_bound_of_continuous (D.bump n).continuous_normed
  obtain ⟨C,hC⟩ := hb
  have hw : Continuous (fun v : ℂ × ℂ => D.weight n v.1 v.2) :=
    (D.bump n).continuous_normed.comp (((D.center_cont n).comp continuous_fst).sub continuous_snd)
  exact (h.comp_snd μ).bdd_smul C hw.aestronglyMeasurable
    (Eventually.of_forall fun v => hC _)

theorem weight_integral (g : ℂ → ℝ) (hg : IntegrableOn g (interior Q)) (hn : ∀ y, 0 ≤ g y) :
    (∫ x in interior Q, ∫ y in interior Q, D.weight n x y * g y) ≤
      4 * ∫ y in interior Q, g y := by
  have hi := D.weight_fubini n g hg
  rw [integral_integral_swap hi,← integral_const_mul]
  refine integral_mono hi.integral_prod_right ((show Integrable g (volume.restrict (interior Q))
    from hg).const_mul _) (fun y => ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (D.weight_reverse n y) (hn y)

theorem sample_jensen (hp : 1 ≤ p) (hp' : p < ⊤)
    (hf : MemLp f p (volume.restrict (interior Q))) (hx : x ∈ Q) :
    ‖D.sample n f x‖ ^ p.toReal ≤
      ∫ y in interior Q, D.weight n x y * ‖f y‖ ^ p.toReal := by
  let μ := volume.restrict (interior Q)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.rect.finite.ne
  let w y := ENNReal.ofReal (D.weight n x y)
  have hw : Measurable w := (D.weight_cont n x).measurable.ennreal_ofReal
  have hwt : ∀ᵐ y ∂μ, w y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwe (y) : (w y).toReal = D.weight n x y :=
    ENNReal.toReal_ofReal (D.weight_nonneg n x y)
  have hwi : Integrable (D.weight n x) μ := D.weight_integrable n x
  let ν := μ.withDensity w
  have hwm : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall (D.weight_nonneg n x)),
      show (∫ y, D.weight n x y ∂μ) = 1 from D.weight_mass n hx, ENNReal.ofReal_one]
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp'.ne hp
  have hn : Integrable (fun y => ‖f y‖) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hw hwt]
    simp_rw [hwe]
    exact D.weight_smul n (hf.integrable hp).norm x
  have hnr : Integrable (fun y => ‖f y‖^p.toReal) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hw hwt]
    simp_rw [hwe]
    exact D.weight_smul n (hf.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' hp'.ne) x
  have hj := (convexOn_rpow hp1).map_integral_le
    (continuousOn_id.rpow_const (fun _ _ => Or.inr p.toReal_nonneg)) isClosed_Ici
    (Eventually.of_forall (fun y => (norm_nonneg (f y)))) hn hnr
  have hl : ‖D.sample n f x‖ ≤ ∫ y, ‖f y‖ ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hw hwt]
    simp_rw [hwe,smul_eq_mul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ‖D.weight n x y • f y‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (D.weight_nonneg _ _ _)]
  refine ((Real.rpow_le_rpow (norm_nonneg _) hl p.toReal_nonneg).trans hj).trans_eq ?_
  rw [integral_withDensity_eq_integral_toReal_smul hw hwt]
  simp_rw [hwe,smul_eq_mul]
  rfl

end Inset
end Ensemble

