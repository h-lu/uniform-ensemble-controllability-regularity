module

public import Ens.Dual

/-! Polynomial columns and evaluation at a spectral value. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Polynomial
variable [CompactSpace X] (A : C(X,Mat K n n)) (B : C(X,Mat K n m))

theorem act_pow (k : ℕ) (f : C(X,Vec K n)) :
    (act A ^ k) f = act (A^k) f := by
  induction k with
  | zero => rw [pow_zero, pow_zero, act_one]; rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', act_mul]
    exact congrArg (act A) ih

theorem aeval_mono (k : ℕ) (c : K) (f : C(X,Vec K n)) :
    aeval (act A) (monomial k c) f = c • act (A^k) f := by
  rw [aeval_monomial, mul_apply_eq_comp,
    ContinuousLinearMap.algebraMap_apply, act_pow]

/-- A single vector of polynomials, acting on the original columns. -/
def generate : (Fin m → Polynomial K) →ₗ[K] C(X, Vec K n) where
  toFun p := ∑ j, aeval (act A) (p j) (column B j)
  map_add' p q := by simp only [Pi.add_apply, map_add, add_apply, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, map_smul, smul_apply, RingHom.id_apply, Finset.smul_sum]

theorem generate_apply (p : Fin m → Polynomial K) :
    generate A B p = ∑ j, aeval (act A) (p j) (column B j) := rfl

theorem generate_single (j : Fin m) (p : Polynomial K) :
    generate A B (Pi.single j p) = aeval (act A) p (column B j) := by
  rw [generate_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, map_zero]
    rfl
  · simp

theorem generated_eq_krylov : LinearMap.range (generate A B) = krylov A B := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    rw [generate_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    induction p j using Polynomial.induction_on' with
    | add _ _ h₁ h₂ =>
      rw [map_add, add_apply]; exact Submodule.add_mem _ h₁ h₂
    | monomial k c =>
      rw [aeval_mono]
      exact Submodule.smul_mem _ _ ((krylov_le_iff_column A B).mp le_rfl _ _)
  · rw [krylov_le_iff_column]
    intro k j
    exact ⟨Pi.single j (Polynomial.X ^ k), by rw [generate_single, aeval_X_pow, act_pow]⟩

theorem generate_mem (p : Fin m → Polynomial K) : generate A B p ∈ krylov A B := by
  rw [← generated_eq_krylov]
  exact ⟨p,rfl⟩

theorem controllable_iff_generate : Controllable A B ↔ DenseRange (generate A B) := by
  rw [controllable_iff_dense, ← generated_eq_krylov]
  rfl

theorem eigen_aeval {D : C(X,Mat ℂ n n)} {z : ℂ} {ℓ : ProfileDual X n}
    (he : ∀ f, ℓ (act D f) = z * ℓ f) (p : Polynomial ℂ) (f : C(X,Vec ℂ n)) :
    ℓ (aeval (act D) p f) = p.eval z * ℓ f := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, add_apply, map_add, h₁, h₂, eval_add, add_mul]
  | monomial k c =>
    rw [aeval_mono, map_smul, eigen_pow he, eval_monomial, mul_assoc, smul_eq_mul]

theorem eigen_generate {D : C(X,Mat ℂ n n)} {z : ℂ} {ℓ : ProfileDual X n}
    (U : C(X,Mat ℂ n m)) (he : ∀ f, ℓ (act D f) = z * ℓ f) (p : Fin m → Polynomial ℂ) :
    ℓ (generate D U p) = ∑ j, (p j).eval z * ℓ (column U j) := by
  simp only [generate_apply, map_sum, eigen_aeval he]

theorem complexProfile_aeval (D : C(X,Mat ℝ n n)) (p : Polynomial ℝ) (f : C(X,Vec ℝ n)) :
    complexProfile (aeval (act D) p f) =
      aeval (act (cmatrix D)) (p.map Complex.ofRealHom) (complexProfile f) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [map_add, add_apply, map_add, h₁, h₂, Polynomial.map_add, map_add, add_apply]
  | monomial k c =>
    rw [aeval_mono, map_smul, complexProfile_act, cmatrix_pow,
      map_monomial, aeval_mono]
    exact (Complex.coe_smul c (act (cmatrix D ^ k) (complexProfile f))).symm

theorem complexProfile_generate (D : C(X,Mat ℝ n n)) (U : C(X,Mat ℝ n m))
    (p : Fin m → Polynomial ℝ) :
    complexProfile (generate D U p) =
    generate (cmatrix D) (cmatrix U) (fun j => (p j).map Complex.ofRealHom) := by
  simp only [generate_apply, map_sum, complexProfile_aeval, complexProfile_column]

end Ensemble

