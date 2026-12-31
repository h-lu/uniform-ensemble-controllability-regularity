module

public import Ens.Row

/-! Vertical oscillatory tests and ordered real derivatives in the estimate (9.11). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

variable {h e d : ℕ} {t : ℝ} {L : RecDual Q q} {W : ThreeDual T}

def wave (t : ℝ) (z : ℂ) := exp ((t:ℂ) * z.im * I)

@[simp] theorem wave_norm (t : ℝ) (z : ℂ) : ‖wave t z‖ = 1 := by
  simp [wave,norm_exp]

@[simp] theorem wave_zero : wave 0 = 1 := by
  funext z
  simp [wave]

theorem wave_add (u t : ℝ) : wave (u+t) = wave u * wave t := by
  funext z
  simp [wave,add_mul,exp_add]

theorem wave_inf (t : ℝ) : ContDiff ℝ ∞ (wave t) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => (z.im:ℂ)) := ofRealCLM.contDiff.comp imCLM.contDiff
  exact ((contDiff_const.mul h).mul contDiff_const).cexp

theorem wave_deriv (t : ℝ) (z v : ℂ) : fderiv ℝ (wave t) z v =
    ((t:ℂ) * I * v.im) * wave t z := by
  have h : HasDerivAt (fun y : ℝ => exp ((t:ℂ)*y*I))
      (wave t z * (t*I)) z.im := by
    simpa [wave] using ((((hasDerivAt_id' z.im).ofReal_comp.const_mul (t:ℂ)).mul_const I).cexp)
  have hh := (h.hasFDerivAt.comp z imCLM.hasFDerivAt).fderiv
  change fderiv ℝ ((fun y : ℝ => exp ((t:ℂ)*y*I)) ∘ im) z v = _
  rw [hh]
  change v.im • (wave t z * (t*I)) = _
  rw [real_smul]
  ring

theorem db_wave (t : ℝ) (z : ℂ) : db (wave t) z = (-(t:ℂ)/2) * wave t z := by
  rw [db_apply,wave_deriv,wave_deriv,one_im,I_im,ofReal_zero,ofReal_one]
  linear_combination ((t:ℂ)*wave t z/2)*I_sq

theorem dir_inf (hf : ContDiff ℝ ∞ f) (b : Bool) : ContDiff ℝ ∞ (dir b f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem wave_mul_inf (hf : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (f * wave t) :=
  hf.mul (wave_inf _)

theorem dir_mul_wave (hf : ContDiff ℝ ∞ f) (t : ℝ) (b : Bool) :
    dir b (f * wave t) = dir b f * wave t +
      ((t:ℂ)*I*(axis b).im) • (f * wave t) := by
  funext z
  simp only [dir,fderiv_mul ((hf.differentiable (by simp)) z)
    (((wave_inf t).differentiable (by simp)) z),add_apply,smul_apply,Pi.smul_apply,smul_eq_mul,
    wave_deriv,Pi.mul_apply,Pi.add_apply]
  ring

theorem db_mul_wave (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    db (f * wave t) = db f * wave t + (-(t:ℂ)/2) • (f * wave t) := by
  funext z
  rw [show f * wave t = fun z => f z * wave t z from rfl,
    db_mul (hf.differentiable (by simp) z) ((wave_inf t).differentiable (by simp) z),db_wave]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring


theorem partial_wave (hf : ContDiff ℝ ∞ f) (v : Directions (j+1)) (t : ℝ) (z : ℂ) :
    let b := v (Fin.last j)
    realPartial v (f * wave t) z =
      realPartial (Fin.init v) (dir b f * wave t) z +
      ((t:ℂ)*I*(axis b).im) * realPartial (Fin.init v) (f * wave t) z := by
  intro b
  let A := (t:ℂ)*I*(axis b).im
  have h1 := smooth_nat (wave_mul_inf (dir_inf hf b) t) j
  have h2 := smooth_nat (wave_mul_inf hf t) j
  have h3 : ContDiff ℝ j (A • (f * wave t)) := h2.const_smul A
  rw [partial_last (smooth_nat (wave_mul_inf hf _) _)]
  change realPartial _ (dir b (f * wave t)) _ = _
  rw [dir_mul_wave hf]
  unfold realPartial
  rw [iteratedFDeriv_add_apply h1.contDiffAt h3.contDiffAt,iteratedFDeriv_const_smul_apply h2.contDiffAt]
  rfl

theorem partial_wave_bound (hc : IsCompact Q) (hf : ContDiff ℝ ∞ f) (v : Directions j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| → ∀ z ∈ Q,
      ‖realPartial v (f * wave t) z‖ ≤ C * |t|^j := by
  induction j generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨|C|,abs_nonneg _,fun t _ z hz => ?_⟩
    rw [partial_zero,Pi.mul_apply,norm_mul,wave_norm,pow_zero]
    exact mul_le_mul_of_nonneg_right ((hC z hz).trans (le_abs_self _)) zero_le_one
  | succ j ih =>
    let b := v (Fin.last j)
    obtain ⟨C,hC,h⟩ := ih (dir_inf hf b) (Fin.init v)
    obtain ⟨D,hD,h'⟩ := ih hf (Fin.init v)
    refine ⟨C+D,by positivity,fun t ht z hz => ?_⟩
    have hh : ‖(t:ℂ)*I*(axis b).im‖ ≤ |t| := by
      rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) ((abs_im_le_norm _).trans_eq (axis_norm _))
    rw [partial_wave hf,add_mul]
    refine (norm_add_le _ _).trans (add_le_add
      ((h t ht z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
        (Nat.le_succ _)) hC)) ?_)
    rw [norm_mul]
    exact (mul_le_mul hh (h' t ht z hz) (norm_nonneg _) (abs_nonneg _)).trans_eq (by ring)

theorem record_wave_bound [CompactSpace Q] (q : ℕ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| → ‖record Q q (f * wave t)‖ ≤ C * |t|^q := by
  choose c hc h using fun i : (j : Fin (q+1)) × Directions j =>
    partial_wave_bound (isCompact_iff_compactSpace.mpr inferInstance : IsCompact Q) hf i.2
  have hC := Finset.sum_nonneg (s := Finset.univ) (f := c) fun i _ => hc i
  refine ⟨_,hC,fun t ht => rec_bound (smooth_nat (wave_mul_inf hf _) q) (by positivity) ?_⟩
  intro j v z hz
  exact (h ⟨j,v⟩ t ht z hz).trans (mul_le_mul
    (Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ _))
    (pow_le_pow_right₀ ht (Nat.le_of_lt_succ j.isLt)) (by positivity) hC)

end Ensemble

