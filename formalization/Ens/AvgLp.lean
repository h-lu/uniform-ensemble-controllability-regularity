module

public import Ens.AvgBound
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Strong Lp convergence after restriction to the open rectangle, also at p = 1. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
  {Q : Set ℂ} {j k q d m : ℕ} {p : ℝ≥0∞} {φ : ℂ → ℝ} {z x c : ℂ} {r t : ℝ}

theorem small_factor {M : ℝ≥0∞} (hM : M ≠ ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ M * ENNReal.ofReal δ < ENNReal.ofReal ε := by
  have ht := ENNReal.Tendsto.const_mul (a := M) (ENNReal.tendsto_ofReal Inset.gap_limit)
    (Or.inr hM)
  rw [ENNReal.ofReal_zero,mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  exact ⟨_,Inset.gap_pos n,hn⟩

omit [NormedSpace ℝ E] in
theorem lp_from_uniform (hQ : Rectangle Q) (p : ℝ≥0∞) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℂ → E, ContinuousOn f Q → (∀ z ∈ Q, ‖f z‖ < δ) →
        eLpNorm f p (volume.restrict (interior Q)) < ENNReal.ofReal ε := by
  obtain ⟨δ,hd,h⟩ := small_factor
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr p.toReal_nonneg) hQ.finite.ne) he
  refine ⟨δ,hd,fun f hf hx => ?_⟩
  refine (eLpNorm_le_of_ae_bound (C := δ) (compact_memLp hQ.compact hf p).aestronglyMeasurable
    ?_).trans_lt (by rw [Measure.restrict_apply_univ]; exact h)
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  exact (hx _ (interior_subset hz)).le

omit [NormedSpace ℝ E] in
theorem lp_triangle {μ : Measure ℂ} (hp : 1 ≤ p) (f g h : ℂ → E) :
    eLpNorm (f-h) p μ ≤ eLpNorm (f-g) p μ + eLpNorm (g-h) p μ := by
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le hp)
  rw [sub_add_sub_cancel]

theorem lp_halves {a b c : ℝ≥0∞} {ε : ℝ} (he : 0 < ε) (hle : c ≤ a+b)
    (ha : a < ENNReal.ofReal (ε/2)) (hb : b < ENNReal.ofReal (ε/2)) : c < ENNReal.ofReal ε := by
  refine (hle.trans_lt (ENNReal.add_lt_add ha hb)).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le,add_halves]

namespace Inset

variable (D : Inset Q) (n : ℕ)

theorem scaled_bound (hp : 1 ≤ p) (hp' : p < ⊤)
    (hf : MemLp f p (volume.restrict (interior Q))) (j : ℕ) :
    eLpNorm (D.scaled n j f) p (volume.restrict (interior Q)) ≤
      ENNReal.ofReal ((4:ℝ)^p.toReal⁻¹) * eLpNorm f p (volume.restrict (interior Q)) := by
  let μ := volume.restrict (interior Q)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.rect.finite.ne
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hi := hf.integrable_norm_rpow hp0 hp'.ne
  have hs : Continuous (D.scaled n j f) :=
    continuous_const.smul (D.sample_smooth n (hf.integrable hp)).continuous
  have hm := compact_memLp D.rect.compact hs.continuousOn p
  have h1 : (∫ x, ‖D.scaled n j f x‖ ^ p.toReal ∂μ) ≤
      4 * ∫ y, ‖f y‖ ^ p.toReal ∂μ := by
    refine le_trans ?_ (D.weight_integral n _ hi (fun _ => by positivity))
    refine integral_mono_ae (hm.integrable_norm_rpow hp0 hp'.ne)
      (D.weight_fubini n _ hi).integral_prod_left ?_
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    refine le_trans ?_ (D.sample_jensen n hp hp' hf (interior_subset hx))
    apply Real.rpow_le_rpow (norm_nonneg _) _ p.toReal_nonneg
    rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (ratio_pos n) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (ratio_pos n).le (ratio_bounds n).2)
  rw [hm.eLpNorm_eq_integral_rpow_norm hp0 hp'.ne,hf.eLpNorm_eq_integral_rpow_norm hp0 hp'.ne,
    ← ENNReal.ofReal_mul (by positivity),← Real.mul_rpow (by norm_num)
      (integral_nonneg (fun _ => by positivity))]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    h1 (inv_nonneg.mpr p.toReal_nonneg))

theorem scaled_sub (hf : IntegrableOn f (interior Q)) (hg : IntegrableOn g (interior Q))
    (j : ℕ) : D.scaled n j (f-g) = D.scaled n j f - D.scaled n j g := by
  funext x
  change ratio n ^ j • (∫ y in interior Q, D.weight n x y • (f y - g y)) = _
  simp_rw [smul_sub]
  rw [integral_sub (D.weight_smul n hf x) (D.weight_smul n hg x),smul_sub]
  rfl


variable [CompleteSpace E]

theorem scaled_close (hp : 1 ≤ p) (hp' : p < ⊤)
    (hf : MemLp f p (volume.restrict (interior Q))) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, eLpNorm (D.scaled n j f - f) p (volume.restrict (interior Q)) <
      ENNReal.ofReal ε := by
  let μ := volume.restrict (interior Q)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.rect.finite.ne
  let C := ENNReal.ofReal ((4:ℝ)^p.toReal⁻¹)
  have hC : C + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,by simp⟩
  obtain ⟨η,hη,hb⟩ := small_factor hC (half_pos he)
  obtain ⟨g,hg,hg'⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp'.ne
    (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨δ,hδ,hδ'⟩ := lp_from_uniform (E := E) D.rect p (half_pos he)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (D.scaled_limit g.continuous.continuousOn j)
    δ hδ] with n hn
  have h1 : eLpNorm (D.scaled n j g - ⇑g) p μ < ENNReal.ofReal (ε/2) := by
    refine hδ' _ ((continuous_const.smul (D.sample_smooth n (hg'.integrable hp)).continuous).sub
      g.continuous).continuousOn fun x hx => ?_
    simpa only [Pi.sub_apply,← dist_eq_norm,dist_comm] using hn x hx
  have h2 : eLpNorm (D.scaled n j f - D.scaled n j g) p μ + eLpNorm (⇑g-f) p μ <
      ENNReal.ofReal (ε/2) := by
    rw [← D.scaled_sub n (hf.integrable hp) (hg'.integrable hp),eLpNorm_sub_comm (f := ⇑g)]
    refine lt_of_le_of_lt (add_le_add (D.scaled_bound n hp hp' (hf.sub hg') j) le_rfl) ?_
    rw [← add_one_mul]
    exact (mul_le_mul_right hg _).trans_lt hb
  apply lp_halves he _ h2 h1
  rw [add_right_comm]
  exact (lp_triangle hp _ (D.scaled n j g) _).trans
    (add_le_add le_rfl (lp_triangle hp _ g _)) |>.trans_eq (add_assoc _ _ _).symm

end Inset
end Ensemble

