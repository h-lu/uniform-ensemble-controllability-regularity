module

public import Ens.Dbar
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import SeveralComplexVariables.CauchyTransform
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The kernels obtained by differentiating the fundamental solution in (9.6). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff Real
variable {R : ℝ} {x y z : ℂ} {n b : ℕ}

/-- The unnormalized kernel for order n+1, with b extra angular factors. -/
def ck (n b : ℕ) (z : ℂ) := conj z ^ (n+b) * z⁻¹ ^ (b+1)

def spin (z : ℂ) := conj z * z⁻¹

theorem spin_mul (z : ℂ) : spin z * z = conj z := by
  by_cases h : z = 0
  · simp [h]
  · rw [spin,mul_assoc,inv_mul_cancel₀ h,mul_one]

theorem norm_spin (z : ℂ) : ‖spin z‖ ≤ 1 := by
  rw [spin,norm_mul,norm_conj,norm_inv]
  exact mul_inv_le_one

theorem norm_ck (n b : ℕ) (z : ℂ) : ‖ck n b z‖ = ‖z‖^n * ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz,ck]
  · rw [ck,norm_mul,norm_pow,norm_conj,norm_pow,norm_inv,pow_add,pow_succ]
    field_simp
    rw [← mul_pow]
    field_simp
    simp

theorem ck_zero (z : ℂ) : ck 0 0 z = z⁻¹ := by simp [ck]

theorem ck_succ (n b : ℕ) (z : ℂ) : ck (n+1) b z = conj z ^ n * spin z ^ (b+1) := by
  rw [ck,spin,mul_pow,← mul_assoc,← pow_add,show n+1+b = n+(b+1) by omega]

theorem spin_osc {w : ℂ} (hz : z ≠ 0) :
    ‖spin w - spin z‖ ≤ 2 * ‖w-z‖ * ‖z‖⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hz),← norm_mul]
  have hh : (spin w - spin z)*z = spin w * (z-w) + conj (w-z) := by
    rw [sub_mul,mul_sub,spin_mul,spin_mul,map_sub]
    ring
  rw [hh,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_conj,norm_sub_rev z w]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (norm_spin _)) le_rfl

theorem spin_pow_osc {w : ℂ} (hz : z ≠ 0) (l : ℕ) :
    ‖spin w ^ l - spin z ^ l‖ ≤ l * (2 * ‖w-z‖ * ‖z‖⁻¹) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : ‖spin w ^ l‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_spin _)
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    rw [show spin w^l * spin w - spin z^l * spin z =
      (spin w^l - spin z^l) * spin z + spin w^l * (spin w-spin z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (norm_spin _)).trans ih)
      ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (spin_osc hz))


theorem ck_osc (n b : ℕ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w z : ℂ}, z ≠ 0 → ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖ck (n+1) b w - ck (n+1) b z‖ ≤ C * ‖w-z‖ * ‖z‖⁻¹ := by
  obtain ⟨L,hL⟩ := (show ContDiffOn ℝ 1 (fun z => conj z ^ n) (closedBall (0:ℂ) R)
      from (conjCLE.contDiff.pow n).contDiffOn).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨(L:ℝ)*R + R^n * (b+1:ℕ) * 2,by positivity,?_⟩
  intro w z hz hz' hw
  have h1 := hL.norm_sub_le (show w ∈ closedBall 0 R by rwa [mem_closedBall,dist_zero_right])
    (show z ∈ closedBall 0 R by rwa [mem_closedBall,dist_zero_right])
  have h2 : ‖spin z ^ (b+1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_spin _)
  have h3 : ‖conj w ^ n‖ ≤ R^n := by
    rw [norm_pow,norm_conj]; exact pow_le_pow_left₀ (norm_nonneg _) hw _
  rw [ck_succ,ck_succ,show conj w ^ n * spin w ^ (b+1) - conj z ^ n * spin z ^ (b+1) =
    (conj w^n - conj z^n)*spin z^(b+1) + conj w^n * (spin w^(b+1) - spin z^(b+1)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) h2).trans h1)
    (mul_le_mul h3 (spin_pow_osc hz _) (norm_nonneg _) (by positivity))).trans ?_
  have h4 : (L:ℝ) * ‖w-z‖ ≤ (L:ℝ) * R * ‖w-z‖ * ‖z‖⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hz),mul_right_comm (L:ℝ) R]
    exact mul_le_mul_of_nonneg_left hz' (by positivity)
  linarith

theorem ck_dir (n b : ℕ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => ck (n+1) b (z + t • v))
      (((n+b+1:ℕ):ℂ) * conj v * ck n b z - ((b+1:ℕ):ℂ) * v * ck n (b+1) z) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hd
  have he := (hc.pow (n+b+1)).mul ((hd.inv (by simpa using hz)).pow (b+1))
  unfold ck
  rw [show n+1+b = n+b+1 by omega]
  convert he using 1
  · rfl
  simp only [Pi.pow_apply,Function.comp_apply,Pi.inv_apply,ContinuousLinearEquiv.coe_coe,
    zero_smul,add_zero,conjCLE_apply,Nat.add_sub_cancel]
  rw [show n + (b+1) = n+b+1 by omega,pow_succ _ (n+b),pow_succ _ (b+1),pow_succ _ b]
  field_simp
  ring

end Ensemble

