module

public import Ens.Plane

/-! The real two-dimensional blocks of (10.4), in arbitrary paired coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

open Complex
variable {σ : Fin n → Fin n} {z : Fin n → ℂ}

def realBlock (σ : Fin n → Fin n) : (Fin n → ℂ) →ₗ[ℝ] Mat ℝ n n where
  toFun z := Matrix.of fun i j =>
    (if i = j then (z i).re else 0) - (if σ i = j then (z i).im else 0)
  map_add' z w := by
    ext i j
    simp only [Matrix.of_apply,Pi.add_apply,add_re,add_im,Matrix.add_apply]
    split_ifs <;> ring
  map_smul' t z := by
    ext i j
    simp only [RingHom.id_apply,Matrix.of_apply,Pi.smul_apply,smul_re,smul_im,
      Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> ring

theorem realBlock_apply (σ : Fin n → Fin n) (z : Fin n → ℂ) (v : Fin n → ℝ) (i) :
    (realBlock σ z *ᵥ v) i = (z i).re * v i - (z i).im * v (σ i) := by
  simp [realBlock,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem realBlock_complex (σ : Fin n → Fin n) (z : Fin n → ℂ) (v : Vec ℂ n) (i) :
    Matrix.toEuclideanLin ((realBlock σ z).map Complex.ofRealHom) v i =
      (z i).re * v i - (z i).im * v (σ i) := by
  change (((realBlock σ z).map Complex.ofRealHom) *ᵥ v.ofLp) i = _
  simp [realBlock,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul,
    apply_ite Complex.ofReal]

theorem realBlock_adj (hs : Function.Involutive σ) (hz : ∀ i, z (σ i) = conj (z i)) :
    (realBlock σ z)ᴴ = realBlock σ (fun i => conj (z i)) := by
  ext i j
  have h1 : (if j = i then (z j).re else 0) = (if i = j then (z i).re else 0) := by
    by_cases h : i = j <;> simp [h,Ne.symm]
  have h2 : (if σ j = i then (z j).im else 0) = (if σ i = j then -(z i).im else 0) := by
    by_cases h : σ i = j
    · subst j; simp [hs i,hz]
    · have h' : σ j ≠ i := fun e => h (by rw [← e,hs j])
      simp [h,h']
  simp [Matrix.conjTranspose_apply,realBlock,h1,h2]

theorem realBlock_normal (hs : Function.Involutive σ) (hz : ∀ i, z (σ i) = conj (z i)) :
    (realBlock σ z)ᴴ * realBlock σ z = realBlock σ z * (realBlock σ z)ᴴ := by
  rw [realBlock_adj hs hz]
  apply Matrix.mulVec_injective
  funext v i
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  simp only [realBlock_apply,hz,conj_re,conj_im,hs i]
  ring

def blockCoordinate (σ : Fin n → Fin n) (i : Fin n) : Vec ℂ n →L[ℂ] ℂ :=
  (1+I)⁻¹ • (EuclideanSpace.proj i + I • EuclideanSpace.proj (σ i))

theorem blockCoordinate_apply (σ : Fin n → Fin n) (i : Fin n) (v : Vec ℂ n) :
    blockCoordinate σ i v = (1+I)⁻¹ * (v i + I*v (σ i)) := rfl

theorem one_add_I_ne : (1+I : ℂ) ≠ 0 := by
  intro h
  simpa using congrArg re h

theorem blockCoordinate_unit (σ : Fin n → Fin n) (i : Fin n) :
    blockCoordinate σ i (WithLp.toLp 2 (fun _ => 1)) = 1 := by
  rw [blockCoordinate_apply]
  simpa only [WithLp.ofLp_toLp,mul_one] using inv_mul_cancel₀ one_add_I_ne

theorem blockCoordinate_joint (hs : Function.Involutive σ) : Joint (blockCoordinate σ) := by
  intro v w he
  have h (i) : v i + I*v (σ i) = w i + I*w (σ i) :=
    mul_left_cancel₀ (inv_ne_zero one_add_I_ne) (congrFun he i)
  ext i
  have hm := h (σ i)
  rw [hs i] at hm
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  linear_combination h i - I * hm + (v i - w i) * I_sq

theorem blockCoordinate_action (hs : Function.Involutive σ) (hz : ∀ i, z (σ i) = conj (z i))
    (i : Fin n) (v : Vec ℂ n) :
    blockCoordinate σ i (Matrix.toEuclideanLin ((realBlock σ z).map ofRealHom) v) =
      z i * blockCoordinate σ i v := by
  rw [blockCoordinate_apply,blockCoordinate_apply,realBlock_complex,realBlock_complex,hz,
    hs i,conj_re,conj_im,ofReal_neg]
  rw [mul_left_comm (z i)]
  congr 1
  linear_combination (v i + I * v (σ i)) * (re_add_im (z i)) -
    ((z i).im : ℂ) * v (σ i) * I_sq

end Ensemble

