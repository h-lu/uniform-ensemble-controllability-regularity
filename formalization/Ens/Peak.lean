module

public import Ens.Scale
public import Mathlib.Analysis.Complex.Schwarz

/-! Weighted maxima and holomorphic oscillation on a smaller disk. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {a x : ℂ} {R : ℝ} {P : ℂ → E}

omit [NormedSpace ℂ E] in
theorem peak_point (l : ℕ) (hl : 0 < l) (hR : 0 < R)
    (hP : ContinuousOn P (closedBall a R)) (hx : x ∈ closedBall a (R/2)) (hne : P x ≠ 0) :
    ∃ (b : ℂ) (r : ℝ), 0 < r ∧ r ≤ R ∧ P b ≠ 0 ∧
      closedBall b r ⊆ closedBall a R ∧
      (R/4)^l * ‖P x‖ ≤ r^l * ‖P b‖ ∧
      ∀ w ∈ closedBall b r, ‖P w‖ ≤ 2^l * ‖P b‖ := by
  let ρ := fun z => R - dist z a
  have hc : Continuous ρ := by unfold ρ; fun_prop
  have hx' : x ∈ closedBall a R := closedBall_subset_closedBall (by linarith) hx
  obtain ⟨b,hb,hm⟩ := (isCompact_closedBall a R).exists_isMaxOn ⟨x,hx'⟩
    ((hc.continuousOn.pow l).mul hP.norm)
  have hρ : R/2 ≤ ρ x := by unfold ρ; linarith [mem_closedBall.mp hx]
  have h1 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hρ l) (norm_nonneg (P x))).trans (hm hx')
  change (R / 2)^l * ‖P x‖ ≤ ρ b ^ l * ‖P b‖ at h1
  have hp := lt_of_lt_of_le (show 0 < (R/2)^l * ‖P x‖ from
    mul_pos (by positivity) (norm_pos_iff.mpr hne)) h1
  have hb' : 0 < ρ b := lt_of_le_of_ne (sub_nonneg.mpr (mem_closedBall.mp hb)) (by
    intro h
    rw [← h,zero_pow hl.ne',zero_mul] at hp
    exact lt_irrefl _ hp)
  have hbn : P b ≠ 0 := by
    intro h
    simp only [h,norm_zero,mul_zero,lt_self_iff_false] at hp
  let r := ρ b / 2
  have hr : 0 < r := by unfold r; positivity
  have hrw (w) (hw : w ∈ closedBall b r) : r ≤ ρ w := by
    have ht := dist_triangle w b a
    have hh := mem_closedBall.mp hw
    unfold r ρ at *
    linarith
  have hs (w) (hw : w ∈ closedBall b r) : w ∈ closedBall a R :=
    mem_closedBall.mpr (sub_nonneg.mp (hr.le.trans (hrw w hw)))
  refine ⟨b,r,hr,by unfold r ρ; linarith [dist_nonneg (x := b) (y := a)],hbn,
    fun {w} hw => hs w hw,?_,fun w hw => ?_⟩
  · have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1/2:ℝ)^l by positivity)
    rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow] at h
    rw [show (1:ℝ)/2*(R/2) = R/4 by ring,show 1/2*ρ b = r by unfold r; ring] at h
    exact h
  · apply le_of_mul_le_mul_left _ (pow_pos hr l)
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hrw w hw) l)
      (norm_nonneg (P w))).trans (hm (hs w hw))
    rw [← mul_assoc,← mul_pow, show r * 2 = ρ b by unfold r; ring]
    exact h


theorem peak_oscillation {B δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hB : 0 ≤ B) (hR : 0 < R)
    (hd : DifferentiableOn ℂ P (ball a R))
    (hp : ∀ w ∈ closedBall a R, ‖P w‖ ≤ B * ‖P a‖) (hx : x ∈ closedBall a (R * δ)) :
    ‖P x - P a‖ ≤ (B+1) * δ * ‖P a‖ := by
  have hi : x ∈ ball a R := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt
    (mul_lt_of_lt_one_right hR hδ1))
  have hm : MapsTo P (ball a R) (closedBall (P a) ((B+1)*‖P a‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hp _ (ball_subset_closedBall hw)) le_rfl)
  rw [← dist_eq_norm]
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hi).trans
    ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity)).trans ?_)
  apply le_of_eq
  field_simp

theorem lin_lower [FiniteDimensional ℂ F] (A : E →L[ℂ] F) (hi : Function.Injective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, 2 * c * ‖p‖ ≤ ‖A p‖ := by
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let M := L.toContinuousLinearMap
  refine ⟨1 / (2 * (‖M‖ + 1)),by positivity,fun p => ?_⟩
  have he : M (A p) = p := DFunLike.congr_fun hL p
  have h := M.le_opNorm (A p)
  rw [he] at h
  have h' : ‖p‖ ≤ ‖A p‖ * (‖M‖ + 1) := by nlinarith [norm_nonneg (A p)]
  field_simp
  simpa only [mul_comm (‖A p‖)] using h'

theorem oscillation_constants (A : E →L[ℂ] F) (l : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (L : E →L[ℂ] F) (p q : E), ‖L - A‖ ≤ ε → ‖q‖ ≤ 2 ^ l * ‖p‖ →
        ‖q - p‖ ≤ (2 ^ l + 1) * δ * ‖p‖ → ‖L q - A p‖ ≤ c * ‖p‖ := by
  let ε := c / (2 * (2 ^ l + 1))
  let δ := min (1/2) (ε / (‖A‖ + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ'' : ‖A‖ * δ ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < ‖A‖ + 1)).mp
      (min_le_right (1/2) (ε / (‖A‖ + 1)))
    change δ * _ ≤ ε at h
    nlinarith
  refine ⟨ε,δ,hε,hδ,hδ',fun L p q hL hq hqp => ?_⟩
  have h1 := ((L-A).le_opNorm q).trans (mul_le_mul hL hq (norm_nonneg _) hε.le)
  have h2 := (A.le_opNorm (q-p)).trans (mul_le_mul_of_nonneg_left hqp (norm_nonneg _))
  have h3 : ε * (2^l+1) = c / 2 := by unfold ε; field_simp
  rw [show L q - A p = (L-A) q + A (q-p) by rw [map_sub,sub_apply]; abel]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h4 := mul_le_mul_of_nonneg_right hδ'' (show 0 ≤ (2:ℝ)^l + 1 by positivity)
  rw [h3] at h4
  have h5 : ε * 2^l + ‖A‖ * ((2^l+1) * δ) ≤ c := by linarith
  convert mul_le_mul_of_nonneg_right h5 (norm_nonneg p) using 1
  ring

end Ensemble

