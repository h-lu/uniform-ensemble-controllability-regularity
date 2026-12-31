module

public import Ens.Free

/-! A column alignment followed by a square-zero correction for prescribed input. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

theorem align_ones {w : Fin n → K} (hw : w ≠ 0) :
    ∃ P R : Mat K n n, P * R = 1 ∧ R * P = 1 ∧ P *ᵥ w = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  let P : Mat K n n := 1 + Matrix.vecMulVec (1-w) (Pi.single i (w i)⁻¹)
  let R : Mat K n n := 1 - Matrix.vecMulVec (1-w) (Pi.single i 1)
  have hp (v : Fin n → K) (j : Fin n) :
      (P *ᵥ v) j = v j + (1-w j)*((w i)⁻¹ * v i) := by
    rw [show P = _ from rfl,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec,
      single_dotProduct]
    rfl
  have hr (v : Fin n → K) (j : Fin n) :
      (R *ᵥ v) j = v j - (1-w j)*(1 * v i) := by
    rw [show R = _ from rfl,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec,
      single_dotProduct]
    rfl
  have he : P * R = 1 := by
    apply Matrix.mulVec_injective
    funext v j
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,hp,hr,hr]
    field_simp
    ring
  refine ⟨P,R,he,mul_eq_one_comm.mp he,?_⟩
  ext j
  rw [hp,inv_mul_cancel₀ hi,mul_one,add_sub_cancel]
  rfl

theorem mat_left_inv {W : Mat K n l} (h : Function.Injective (Matrix.toEuclideanLin W)) :
    ∃ L : Mat K l n, L * W = 1 := by
  obtain ⟨R,hR⟩ := (Matrix.toEuclideanLin W).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨Matrix.toEuclideanLin.symm R,Matrix.toEuclideanLin.injective ?_⟩
  unfold Matrix.toEuclideanLin
  rw [Matrix.toLpLin_mul 2 2 2,LinearEquiv.apply_symm_apply,Matrix.toLpLin_one]
  exact hR

theorem mat_col_mul (P : Mat K n l) (W : Mat K l m) (j : Fin m) :
    (P*W).col j = P *ᵥ W.col j := rfl

theorem aligned [NeZero l] {W : Mat K n l} (h : Function.Injective (Matrix.toEuclideanLin W)) :
    ∃ (P R : Mat K n n) (L : Mat K l n), P * R = 1 ∧ R * P = 1 ∧
      (P*W).col 0 = 1 ∧ L * (P*W) = 1 := by
  obtain ⟨L,hL⟩ := mat_left_inv h
  have hw : W.col 0 ≠ 0 := by
    intro hz
    have h1 := congrArg (fun D : Mat K l l => D.col 0) hL
    change (L * W).col 0 = (1 : Mat K l l).col 0 at h1
    rw [mat_col_mul,hz,Matrix.mulVec_zero] at h1
    have hh := congrFun h1 0
    simp [Matrix.col] at hh
  obtain ⟨P,R,hp,hr,he⟩ := align_ones hw
  exact ⟨P,R,L*R,hp,hr,he,by rw [Matrix.mul_assoc,← Matrix.mul_assoc R,hr,Matrix.one_mul,hL]⟩

theorem shear_sq [NeZero l] {V : Mat K n l} {L : Mat K l n} (hv : V.col 0 = 1)
    (hL : L * V = 1) {b : Fin l → K} (hb : b 0 = 0) :
    (copies n b * L) * (copies n b * L) = 0 := by
  have hc : copies n b = Matrix.vecMulVec 1 b := by ext; simp [Matrix.vecMulVec_apply]
  have hv' : (copies n b * L) *ᵥ (1 : Fin n → K) = 0 := by
    rw [← hv,← mat_col_mul,Matrix.mul_assoc,hL,Matrix.mul_one]
    ext i
    exact hb
  rw [← Matrix.mul_assoc]
  conv_lhs => lhs; rhs; rw [hc]
  rw [Matrix.mul_vecMulVec,hv']
  ext i j
  simp [Matrix.mul_apply]

theorem shear_inverse {N : Mat K n n} (h : N*N = 0) : (1+N)*(1-N) = 1 := by
  rw [add_mul,one_mul,mul_sub,mul_one,h,sub_zero,sub_add_cancel]

end Ensemble

