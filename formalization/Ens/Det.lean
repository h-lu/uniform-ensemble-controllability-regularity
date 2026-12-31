module

public import Ens.Dense

/-! Real or complex evaluation determinants and the one-column sign test. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

abbrev Functional (X : Type u) [MetricSpace X] [CompactSpace X] (K : Type) [RCLike K] (n : ℕ) :=
  C(X,Vec K n) →L[K] K

def sampleMatrix (L : Fin m → Functional X K n) (U : C(X,Mat K n m)) : Mat K m m :=
  Matrix.of fun i j => L i (column U j)

theorem sampleMatrix_vecMul (L : Fin m → Functional X K n) (U : C(X,Mat K n m)) (w : Fin m → K) :
    w ᵥ* sampleMatrix L U = testInput U (∑ i, w i • L i) := by
  funext j
  change (∑ i, w i * L i (column U j)) = (∑ i, w i • L i) (column U j)
  simp only [sum_apply, smul_apply, smul_eq_mul]

theorem sampleMatrix_continuous (L : Fin m → Functional X K n) :
    Continuous fun U => (sampleMatrix L U).det := by
  apply Continuous.matrix_det
  exact continuous_matrix fun i j =>
    (L i).continuous.comp ((continuous_apply j).comp continuous_column)

theorem sampleMatrix_nonsingular {A : C(X,Mat K n n)} {U B : C(X,Mat K n m)}
    (hc : Controllable A U) {z : K} {L : Fin m → Functional X K n}
    (he : ∀ i f, L i (act A f) = z * L i f) (hb : sampleMatrix L B = 1) :
    (sampleMatrix L U).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
  intro w v hwv
  have hs (r : Fin m → K) (f) :
      (∑ i, r i • L i) (act A f) = z * (∑ i, r i • L i) f := by
    simp only [sum_apply,smul_apply, smul_eq_mul, he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hh := eigen_ext hc (hs w) (hs v)
    ((sampleMatrix_vecMul L U w).symm.trans (hwv.trans (sampleMatrix_vecMul L U v)))
  have ht := (sampleMatrix_vecMul L B w).trans
    ((congrArg (testInput B) hh).trans (sampleMatrix_vecMul L B v).symm)
  simpa [hb] using ht

/-- Replace column j by its image under A - aI. -/
def signInput (A : C(X,Mat K n n)) (B : C(X,Mat K n m)) (j : Fin m) (a : K) :=
  ofColumns (Function.update (column B) j (act A (column B j) - a • column B j))

theorem signInput_det {A : C(X,Mat K n n)} {B : C(X,Mat K n m)}
    {z : K} {L : Fin m → Functional X K n}
    (he : ∀ i f, L i (act A f) = z * L i f) (hb : sampleMatrix L B = 1)
    (j : Fin m) (a : K) : (sampleMatrix L (signInput A B j a)).det = z - a := by
  have ht (i k) : L i (column B k) = if i = k then 1 else 0 :=
    congrArg (fun M : Mat K m m => M i k) hb
  have hh : sampleMatrix L (signInput A B j a) =
      Matrix.diagonal (fun i => if i = j then z-a else 1) := by
    ext i k
    change L i (column (signInput A B j a) k) = _
    rw [signInput,column_ofColumns,Matrix.diagonal_apply]
    by_cases hk : k = j
    · subst k
      rw [Function.update_self,map_sub,he,map_smul,ht,smul_eq_mul]
      split <;> simp
    · rw [Function.update_of_ne hk,ht]
      by_cases hi : i = k <;> simp [hi,hk]
  rw [hh,Matrix.det_diagonal]
  simp

end Ensemble

