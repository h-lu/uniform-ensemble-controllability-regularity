module

public import Ens.Decay
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiating the lacunary cosine series in (9.9). -/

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

open scoped Real
variable {r α : ℝ} {c : ℕ → ℝ} {m : ℕ}

def freq (n : ℕ) := (2:ℝ)^n

theorem freq_ge (n) : 1 ≤ freq n := one_le_pow₀ (by norm_num)

theorem freq_pos (n) : 0 < freq n := zero_lt_one.trans_le (freq_ge n)

structure Rate (r α : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  growth : 1 < 2*r
  ge : 0 ≤ α
  le : α < 1
  holder : r*(2:ℝ)^α < 1

theorem rate_exists (ha : α ∈ Ico (0:ℝ) 1) : ∃ r, Rate r α := by
  have h1 : 1 ≤ (2:ℝ)^α := Real.one_le_rpow (by norm_num) ha.1
  have h2 : (2:ℝ)^α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) ha.2
  have hp : 0 < (2:ℝ)^α := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (one_div_lt_one_div_of_lt hp h2)
  rw [lt_div_iff₀ hp] at hr'
  have h : 0 < r := by linarith
  exact ⟨r,h,by nlinarith,by linarith,ha.1,ha.2,hr'⟩

def Limited (r : ℝ) (m : ℕ) (c : ℕ → ℝ) := ∀ n, 0 ≤ c n ∧ c n * freq n ^ m ≤ r^n

def mode (c : ℕ → ℝ) (k n : ℕ) (y : ℝ) :=
  c n * freq n^k * Real.cos (freq n*y + k*(π/2))

def tone (c : ℕ → ℝ) (k : ℕ) (y : ℝ) := ∑' n, mode c k n y

theorem mode_deriv (c : ℕ → ℝ) (k n : ℕ) (y : ℝ) :
    HasDerivAt (mode c k n) (mode c (k+1) n y) y := by
  have h1 := ((((hasDerivAt_id' y).const_mul (freq n)).add_const
    (k*(π/2):ℝ)).cos).const_mul (c n*freq n^k)
  have he : (↑(k+1:ℕ):ℝ)*(π/2) = k*(π/2)+π/2 := by push_cast; ring
  unfold mode
  rw [he,← add_assoc,Real.cos_add_pi_div_two,pow_succ]
  convert h1 using 1
  ring

theorem Limited.amplitude (hl : Limited r m c) (hk : k ≤ m) (n : ℕ) :
    c n * freq n ^ k ≤ r^n := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (freq_ge n) hk) (hl n).1).trans (hl n).2

theorem Limited.bound (hl : Limited r m c) (hk : k ≤ m) (n : ℕ) (y : ℝ) :
    ‖mode c k n y‖ ≤ r^n := by
  have hp := (hl n).1
  have hq := freq_pos n
  unfold mode
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ c n * freq n ^ k)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (hl.amplitude hk _)

theorem Limited.summable (hl : Limited r m c) (hr : Rate r α) (hk : k ≤ m) (y : ℝ) :
    Summable fun n => mode c k n y :=
  (summable_geometric_of_lt_one hr.pos.le hr.lt).of_norm_bounded fun n => hl.bound hk n y

theorem Limited.cont (hl : Limited r m c) (hr : Rate r α) (hk : k ≤ m) :
    Continuous (tone c k) :=
  continuous_tsum (fun n => by unfold mode; fun_prop)
    (summable_geometric_of_lt_one hr.pos.le hr.lt) (hl.bound hk)

theorem Limited.hasDeriv (hl : Limited r m c) (hr : Rate r α) (hk : k < m) (y : ℝ) :
    HasDerivAt (tone c k) (tone c (k+1) y) y :=
  hasDerivAt_tsum (summable_geometric_of_lt_one hr.pos.le hr.lt)
    (mode_deriv c k) (hl.bound hk) (hl.summable hr hk.le 0) _

theorem Limited.smooth (hl : Limited r m c) (hr : Rate r α) (hk : k + j ≤ m) :
    ContDiff ℝ j (tone c k) := by
  induction j generalizing k with
  | zero => simpa using hl.cont hr hk
  | succ j ih =>
    have hd := hl.hasDeriv hr (show k < m by omega)
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv,
      show deriv (tone c k) = tone c (k+1) from funext fun x => (hd x).deriv]
    exact ⟨fun x => (hd x).differentiableAt,by simp,ih (by omega)⟩

theorem Limited.iter (hl : Limited r m c) (hr : Rate r α) (hk : k ≤ m) :
    iteratedDeriv k (tone c 0) = tone c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    exact funext fun y => (hl.hasDeriv hr hk y).deriv


theorem cos_holder (hr : Rate r α) (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ 2 * |x-y|^α := by
  by_cases hh : x = y
  · rw [hh,sub_self,abs_zero]; positivity
  rcases le_total |x-y| 1 with h|h
  · have h1 := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hh)) h hr.le.le
    rw [Real.rpow_one] at h1
    linarith [Real.abs_cos_sub_cos_le x y,abs_nonneg (x-y)]
  · linarith [abs_sub (Real.cos x) (Real.cos y),Real.abs_cos_le_one x,Real.abs_cos_le_one y,
      Real.one_le_rpow h hr.ge]

theorem Limited.holder_mode (hl : Limited r m c) (hr : Rate r α) (n : ℕ) (x y : ℝ) :
    ‖mode c m n x - mode c m n y‖ ≤ (r*2^α)^n * (2*|x-y|^α) := by
  have hp := (hl n).1
  have hq := freq_pos n
  unfold mode
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ c n * freq n ^ m)]
  refine (mul_le_mul (hl n).2 (cos_holder hr _ _) (abs_nonneg _) (pow_nonneg hr.pos.le _)).trans_eq ?_
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos hq,Real.mul_rpow hq.le (abs_nonneg _),
    freq,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_pow]
  ring

theorem Limited.holder (hl : Limited r m c) (hr : Rate r α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      ‖iteratedDeriv m (tone c 0) x - iteratedDeriv m (tone c 0) y‖ ≤ C * |x-y|^α := by
  have hp : 0 ≤ r*2^α := mul_nonneg hr.pos.le (by positivity)
  let L := ∑' n : ℕ, (r*2^α)^n
  have hL : 0 ≤ L := tsum_nonneg (fun n => pow_nonneg hp n)
  refine ⟨L*2,by positivity,fun x y => ?_⟩
  unfold L
  rw [hl.iter hr le_rfl,tone,tone,← (hl.summable hr le_rfl x).tsum_sub (hl.summable hr le_rfl y),
    mul_assoc,← tsum_mul_right]
  have hs := (summable_geometric_of_lt_one hp hr.holder).mul_right (2*|x-y|^α)
  have ht := ((hl.summable hr le_rfl x).sub (hl.summable hr le_rfl y)).norm
  exact (norm_tsum_le_tsum_norm ht).trans
    (ht.tsum_le_tsum (fun n => hl.holder_mode hr n x y) hs)

theorem Limited.tone_bound (hl : Limited r m c) (hr : Rate r α) (y : ℝ) :
    ‖tone c 0 y‖ ≤ (1-r)⁻¹ := by
  have h := (hl.summable hr (Nat.zero_le _) y).norm
  rw [← tsum_geometric_of_lt_one hr.pos.le hr.lt]
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum
    (fun n => hl.bound (Nat.zero_le _) n y) (summable_geometric_of_lt_one hr.pos.le hr.lt))

end Ensemble

