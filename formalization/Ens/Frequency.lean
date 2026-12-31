module

public import Ens.Lacunary

/-! The two signed frequencies of a single cosine test. -/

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

theorem freq_gap (hj : j < n) : 2 * freq j ≤ freq n := by
  unfold freq
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) hj

theorem freq_gap_abs (hj : j ≠ n) :
    1 ≤ |-freq n + freq j| ∧ freq n ≤ 2 * |-freq n + freq j| := by
  rcases lt_or_gt_of_ne hj with h|h
  · constructor <;> linarith [freq_gap h,freq_ge j,neg_le_abs (-freq n+freq j)]
  · constructor <;> linarith [freq_gap h,freq_ge n,le_abs_self (-freq n+freq j)]

theorem freq_gap_neg (n j : ℕ) :
    1 ≤ |-freq n + -freq j| ∧ freq n ≤ 2 * |-freq n + -freq j| := by
  constructor <;> linarith [freq_ge j,freq_ge n,neg_le_abs (-freq n + -freq j)]

theorem mode_wave (c : ℕ → ℝ) (j : ℕ) (f : ℂ → ℂ) (t : ℝ) :
    (f * wave t) * vertical (mode c 0 j) =
      ((c j:ℂ)/2) • (f * wave (t+freq j) + f * wave (t + -freq j)) := by
  rw [wave_add,wave_add]
  funext z
  simp [mode,vertical,wave,Complex.cos]
  ring

def osc (W : ThreeDual T) (f : ℂ → ℂ) (t : ℝ) := W (cube T (f * wave t))

theorem osc_mode (hc : IsCompact T) (hf : Continuous f) (W : ThreeDual T)
    (c : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    W (cube T ((f * wave t) * vertical (mode c 0 j))) =
      (c j:ℂ)/2 * (osc W f (t+freq j) + osc W f (t + -freq j)) := by
  have h1 (s) := inThree_mul hc (inThree_cont hc hf) (wave_inf s).continuous
  rw [mode_wave,cube_smul ((h1 _).add (h1 _)),cube_add (h1 _) (h1 _),
    map_smul,map_add,smul_eq_mul]
  rfl

variable {C : ℝ}

theorem osc_gap (h : ∀ t : ℝ, 1 ≤ |t| → |t|^e * ‖osc W f t‖ ≤ C)
    (ht : 1 ≤ |t| ∧ freq n ≤ 2 * |t|) :
    (freq n)^e * ‖osc W f t‖ ≤ 2^e*C := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos n).le ht.2 e)
    (norm_nonneg (osc W f t))
  rw [mul_pow,mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (h t ht.1) (by positivity))

theorem mode_error (hc : IsCompact T) (hf : Continuous f) (hl : Limited r m c)
    (hC : 0 ≤ C) (h : ∀ t : ℝ, 1 ≤ |t| → |t|^e * ‖osc W f t‖ ≤ C) (n j : ℕ) :
    (freq n)^e * ‖W (cube T ((f * wave (-freq n)) * vertical (mode c 0 j))) -
      (if j = n then (c n:ℂ)/2 * W (cube T f) else 0)‖ ≤ r^j * (2^e * C) := by
  let A := if j = n then (0:ℂ) else osc W f (-freq n + freq j)
  let B := osc W f (-freq n + -freq j)
  have hA : (freq n)^e * ‖A‖ ≤ 2^e*C := by
    unfold A
    split_ifs with hj
    · rw [norm_zero,mul_zero]; positivity
    · exact osc_gap h (freq_gap_abs hj)
  have hB : (freq n)^e * ‖B‖ ≤ 2^e*C := osc_gap h (freq_gap_neg _ _)
  have he : W (cube T ((f * wave (-freq n)) * vertical (mode c 0 j))) -
      (if j = n then (c n:ℂ)/2 * W (cube T f) else 0) =
      (c j:ℂ)/2 * (A+B) := by
    rw [osc_mode hc hf]
    by_cases hj : j = n
    · subst j
      simp [A,B,osc,mul_add]
    · simp [A,B,hj]
  have hp := (hl j).1
  have hm : c j ≤ r^j := by simpa using hl.amplitude (Nat.zero_le _) j
  rw [he,norm_mul,norm_div,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_nonneg hp,
    mul_left_comm]
  have ht : (freq n)^e * ‖A+B‖ ≤ 2*(2^e*C) := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (pow_nonneg (freq_pos n).le _)).trans ?_
    rw [mul_add]
    linarith
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c j/2)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2^e*C)])

end Ensemble

