module

public import Ens.Wave

/-! Descending the antiholomorphic derivative stack to get the full h−q powers of Fourier decay. -/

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

def waveVal (W : ThreeDual T) (j : ℕ) (f : ℂ → ℂ) (t : ℝ) :=
  W (cube T (dbJ j (f * wave t)))

theorem waveVal_succ (hc : IsCompact T) (hf : ContDiff ℝ ∞ f) (W : ThreeDual T)
    (j : ℕ) (t : ℝ) :
    waveVal W (j+1) f t = waveVal W j (db f) t + (-(t:ℂ)/2)*waveVal W j f t := by
  have h0 : ContDiff ℝ ∞ (db f) := dbJ_inf hf 1
  have h1 := wave_mul_inf h0 t
  have h2 := wave_mul_inf hf t
  have h3 : ContDiff ℝ ∞ ((-(t:ℂ)/2) • (f * wave t)) := h2.const_smul (-(t:ℂ)/2)
  unfold waveVal
  rw [dbJ_succ',db_mul_wave hf,dbJ_plus (smooth_nat h1 j) (smooth_nat h3 j),
    cube_add (inThree_cont hc (dbJ_inf h1 _).continuous) (inThree_cont hc (dbJ_inf h3 _).continuous),
    dbJ_const _ (smooth_nat h2 j),
    cube_smul (inThree_cont hc (dbJ_inf h2 _).continuous),map_add,map_smul,smul_eq_mul]

@[simp] theorem wave_coeff_norm (t : ℝ) : ‖-(t:ℂ)/2‖ = |t|/2 := by
  rw [norm_div,norm_neg,norm_real,Real.norm_eq_abs,Complex.norm_ofNat]

theorem cube_wave_norm (hc : IsCompact T) (hf : Continuous f) (t : ℝ) :
    ‖cube T (f * wave t)‖ ≤ ‖cube T f‖ := by
  have h1 := inThree_cont hc hf
  have h2 := inThree_mul hc h1 (wave_inf t).continuous
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cube_ae h1,cube_ae h2] with x hx hx'
  rw [hx,hx',Pi.mul_apply,norm_mul,wave_norm,mul_one]

def Decays (W : ThreeDual T) (k j : ℕ) :=
  ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| →
    |t|^k * ‖waveVal W j f t‖ ≤ C * |t|^j

theorem crude_decay (hc : IsCompact T) (W : ThreeDual T) (j : ℕ) : Decays W 0 j := by
  induction j with
  | zero =>
    intro f hf
    refine ⟨‖W‖ * ‖cube T f‖,by positivity,fun t _ => ?_⟩
    rw [pow_zero,one_mul,mul_one]
    exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (cube_wave_norm hc hf.continuous t) (norm_nonneg _))
  | succ j ih =>
    intro f hf
    obtain ⟨A,hA,ha⟩ := ih (db f) (dbJ_inf hf 1)
    obtain ⟨B,hB,hb⟩ := ih f hf
    refine ⟨A+B,by positivity,fun t ht => ?_⟩
    simp only [pow_zero,one_mul] at ha hb ⊢
    rw [waveVal_succ hc hf,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((ha t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_succ _)) hA)) ?_)
    rw [norm_mul,wave_coeff_norm]
    refine (mul_le_mul (show |t|/2 ≤ |t| by linarith) (hb t ht) (norm_nonneg _)
      (abs_nonneg t)).trans_eq ?_
    ring

theorem improve_decay (hc : IsCompact T) (hj : Decays W k j) (hs : Decays W (k+1) (j+1)) :
    Decays W (k+1) j := by
  intro f hf
  obtain ⟨A,hA,ha⟩ := hj (db f) (dbJ_inf hf 1)
  obtain ⟨B,hB,hb⟩ := hs f hf
  refine ⟨2*(B+A),by positivity,fun t ht => ?_⟩
  have ht' : 0 < |t| := by linarith
  have hb' : |t|^k * ‖waveVal W (j+1) f t‖ ≤ B * |t|^j := by
    apply le_of_mul_le_mul_left _ ht'
    simpa only [pow_succ',← mul_assoc,mul_comm B,mul_left_comm B] using hb t ht
  have he : (-(t:ℂ)/2) * waveVal W j f t =
      waveVal W (j+1) f t - waveVal W j (db f) t := by
    rw [waveVal_succ hc hf,add_sub_cancel_left]
  have hh := (mul_le_mul_of_nonneg_left
    ((congrArg norm he).trans_le (norm_sub_le _ _)) (pow_nonneg ht'.le k)).trans
      (by rw [mul_add]; exact add_le_add hb' (ha t ht) :
        _ ≤ B * |t|^j + A * |t|^j)
  rw [norm_mul,wave_coeff_norm] at hh
  rw [pow_succ]
  linarith


theorem stack_decay [CompactSpace Q] (hc : IsCompact T) (hW : Represents h L W)
    (hke : k + q ≤ h) (hj : j ≤ h) : Decays W k j := by
  induction k generalizing j with
  | zero => exact crude_decay hc _ _
  | succ k ih =>
    induction hj using Nat.decreasingInduction with
    | self =>
      intro f hf
      obtain ⟨A,hA,ha⟩ := record_wave_bound (Q := Q) q hf
      refine ⟨‖L‖*A,by positivity,fun t ht => ?_⟩
      rw [waveVal,hW _ (wave_mul_inf hf _)]
      calc
        _ ≤ |t|^(k+1) * (‖L‖ * (A * |t|^q)) := mul_le_mul_of_nonneg_left
          ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha t ht) (norm_nonneg _))) (by positivity)
        _ = (‖L‖ * A) * |t|^(k+1+q) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hke) (by positivity)
    | of_succ j hj hs => exact improve_decay hc (ih (by omega) (by omega)) hs

theorem fourier_estimate [CompactSpace Q] (hc : IsCompact T) (hW : Represents h L W)
    (he : e + q ≤ h) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| →
      |t|^e * ‖W (cube T (f * wave t))‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := stack_decay hc hW he (Nat.zero_le _) f hf
  exact ⟨C,hC,fun t ht => by simpa [waveVal] using h t ht⟩

end Ensemble

