module

public import Ens.Uniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Smooth oscillatory graph refinement and the adapted speed in Lemma 4.1. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

namespace Curves

def line (φ : ℝ → ℝ) (x : ℝ) : ℂ := ⟨x,φ x⟩
def velocity (φ : ℝ → ℝ) (x : ℝ) : ℂ := ⟨1,deriv φ x⟩
def scale (n : ℕ) : ℝ := n+1
def phase (n : ℕ) (x : ℝ) := scale n ^ 2 * x
def wiggle (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) :=
  φ x + Real.sin (phase n x) / scale n
def clock (n : ℕ) (x : ℝ) := x + Real.sin (2 * phase n x) / (2 * scale n ^ 2)
def speed (n : ℕ) (x : ℝ) := 2 * Real.cos (phase n x)^2

theorem scale_pos (n) : 0 < scale n := by unfold scale; positivity

@[simp] theorem wiggle_at_zero (φ) (n) : wiggle n φ 0 = φ 0 := by simp [wiggle,phase]
@[simp] theorem clock_at_zero (n) : clock n 0 = 0 := by simp [clock,phase]

theorem scale_lim (hn : Tendsto N F atTop) :
    Tendsto (fun i => 1 / scale (N i)) F (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn

theorem clock_lim (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) :
    Tendsto (fun i => clock (N i) (u i)) F (𝓝 x) := by
  have h : Tendsto (fun i => Real.sin (2*phase (N i) (u i)) / (2*scale (N i)^2)) F (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => (1/scale (N i))^2) ?_ (by simpa using (scale_lim hn).pow 2)
    intro i
    have hp := scale_pos (N i)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*scale (N i)^2),
      div_pow,one_pow]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity)
      (by linarith [sq_nonneg (scale (N i))])
  simpa only [add_zero] using! hu.add h

theorem wiggle_lim (hc : Continuous φ) (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) :
    Tendsto (fun i => wiggle (N i) φ (u i)) F (𝓝 (φ x)) := by
  have h : Tendsto (fun i => Real.sin (phase (N i) (u i)) / scale (N i)) F (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (scale_lim hn)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (scale_pos _)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (scale_pos _).le
  simpa only [add_zero] using! (hc.continuousAt.tendsto.comp hu).add h

theorem line_lim {ψ : ι → ℝ → ℝ} (hu : Tendsto u F (𝓝 x))
    (hp : Tendsto (fun i => ψ i (u i)) F (𝓝 (φ x))) :
    Tendsto (fun i => line (ψ i) (u i)) F (𝓝 (line φ x)) :=
  Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp (hu.prodMk_nhds hp)

theorem line_cont (hc : Continuous φ) : Continuous (line φ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hc)

theorem line_deriv (hc : ContDiff ℝ 1 φ) (x : ℝ) :
    HasDerivAt (line φ) (velocity φ x) x := by
  have h := (hasDerivAt_id' x).ofReal_comp.add
    (((hc.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).mul_const Complex.I)
  have e (a b : ℝ) : (a:ℂ) + (b:ℂ) * Complex.I = ⟨a,b⟩ :=
    Complex.re_add_im ⟨a,b⟩
  simp only [Pi.add_def,e] at h
  exact h

theorem velocity_cont (hc : ContDiff ℝ 1 φ) : Continuous (velocity φ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (hc.continuous_deriv le_rfl))

theorem velocity_ge (φ) (x) : 1 ≤ ‖velocity φ x‖ := by
  simpa [velocity] using Complex.abs_re_le_norm (velocity φ x)

theorem velocity_ne (φ) (x) : velocity φ x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (velocity_ge φ x))

theorem phase_deriv (n x) : HasDerivAt (phase n) (scale n ^ 2) x := by
  simpa using! (hasDerivAt_id' x).const_mul (scale n ^ 2)

theorem clock_deriv (n x) : HasDerivAt (clock n) (speed n x) x := by
  refine ((hasDerivAt_id' x).add ((((phase_deriv n x).const_mul 2).sin).div_const
    (2*scale n^2))).congr_deriv ?_
  have hp := scale_pos n
  rw [Real.cos_two_mul]
  unfold speed
  field_simp
  ring

theorem wiggle_smooth (hc : ContDiff ℝ 1 φ) (n) : ContDiff ℝ 1 (wiggle n φ) := by
  unfold wiggle phase
  fun_prop

theorem wiggle_deriv (hc : ContDiff ℝ 1 φ) (n x) :
    deriv (wiggle n φ) x = deriv φ x + scale n * Real.cos (phase n x) := by
  refine HasDerivAt.deriv ?_
  refine (((hc.differentiable one_ne_zero x).hasDerivAt).add
    ((phase_deriv n x).sin.div_const (scale n))).congr_deriv ?_
  have hp := scale_pos n
  field_simp

theorem speed_le (n x) : ‖(speed n x : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,speed,abs_of_nonneg (by positivity)]
  nlinarith [sq_le_sq.mpr (show |Real.cos (phase n x)| ≤ |(1:ℝ)| by
    simpa using Real.abs_cos_le_one (phase n x))]


theorem slow_bound (hc : ContDiff ℝ 1 φ) (n x) :
    ‖(speed n x : ℂ) / velocity (wiggle n φ) x‖ ≤
      1 / scale n * (2 * (1 + |deriv φ x|)) := by
  let D := ‖velocity (wiggle n φ) x‖
  let c := Real.cos (phase n x)
  have hm : 1 ≤ D := velocity_ge _ _
  have h : |deriv φ x + scale n * c| ≤ D := by
    rw [← wiggle_deriv hc]
    exact Complex.abs_im_le_norm (velocity (wiggle n φ) x)
  have h' : scale n * |c| ≤ D + |deriv φ x| := by
    rw [← abs_of_pos (scale_pos n),← abs_mul]
    simpa only [add_sub_cancel_left] using
      (abs_sub (deriv φ x + scale n*c) (deriv φ x)).trans (add_le_add h le_rfl)
  have hl : c^2 * scale n ≤ D * (1 + |deriv φ x|) := by
    calc
      _ ≤ |c| * scale n := mul_le_mul_of_nonneg_right (by
        rw [← sq_abs,sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (scale_pos n).le
      _ ≤ D + |deriv φ x| := (mul_comm _ _).trans_le h'
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg (deriv φ x))]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,speed,abs_of_nonneg (by positivity)]
  change 2*c^2/D ≤ _
  rw [div_le_iff₀ (zero_lt_one.trans_le hm),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀
    (scale_pos n)]
  linarith

theorem slow_lim (hc : ContDiff ℝ 1 φ) (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) :
    Tendsto (fun i => (speed (N i) (u i) : ℂ) / velocity (wiggle (N i) φ) (u i)) F (𝓝 0) := by
  refine squeeze_zero_norm (fun _ => slow_bound hc _ _) ?_
  have h := (hc.continuous_deriv le_rfl).continuousAt.tendsto.comp hu
  simpa only [zero_mul] using! (scale_lim hn).mul ((h.abs.const_add 1).const_mul 2)

end Curves
end Ensemble

