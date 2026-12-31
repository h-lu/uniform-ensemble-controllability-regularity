module

public import Ens.Taylor
public import Mathlib.Algebra.Polynomial.Taylor

/-! Polynomial primitives with freely prescribed initial data and moving Taylor centers. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

def pd (k : ℕ) (P : Polynomial ℂ) := derivative^[k] P

@[simp] theorem pd_zero (P) : pd 0 P = P := rfl

theorem pd_succ (k : ℕ) (P) : pd (k+1) P = derivative (pd k P) :=
  Function.iterate_succ_apply' _ _ _

theorem pd_der (k : ℕ) (P) : pd (k+1) P = pd k (derivative P) :=
  Function.iterate_succ_apply _ _ _

@[simp] theorem pd_add (k : ℕ) (P R) : pd k (P+R) = pd k P + pd k R := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pd_succ,pd_succ k P,pd_succ k R,ih,map_add]

theorem poly_primitive (R : Polynomial ℂ) : ∃ P, derivative P = R := by
  induction R using Polynomial.induction_on' with
  | add _ _ h k =>
    obtain ⟨P,h⟩ := h
    obtain ⟨Q,k⟩ := k
    exact ⟨P+Q,by rw [map_add,h,k]⟩
  | monomial k a =>
    exact ⟨monomial (k+1) (a/(↑(k+1:ℕ):ℂ)),by rw [derivative_monomial,
      div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k),Nat.add_sub_cancel]⟩

theorem poly_primitive_data (k : ℕ) (R : Polynomial ℂ) (z : ℂ) (g : ℕ → ℂ) :
    ∃ P, pd k P = R ∧ ∀ j < k, (pd j P).eval z = g j := by
  induction k generalizing g with
  | zero => exact ⟨R,rfl,fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨Q,hQ,h⟩ := ih (fun j => g (j+1))
    obtain ⟨W,hW⟩ := poly_primitive Q
    let P := W + C (g 0 - W.eval z)
    have hp : derivative P = Q := by simp [P,hW]
    refine ⟨P,by rw [pd_der,hp,hQ],fun j hj => ?_⟩
    cases j with
    | zero => simp [P]
    | succ j => rw [pd_der,hp,h j (by omega)]

def moving (P : Polynomial ℂ) (j k : ℕ) (w z : ℂ) :=
  ∑ i ∈ Finset.range (k+1), (pd (j+i) P).eval z * (w-z)^i / i.factorial

@[simp] theorem moving_same (P : Polynomial ℂ) (j k : ℕ) (w : ℂ) :
    moving P j k w w = (pd j P).eval w := by
  unfold moving
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · simp

theorem moving_succ (P : Polynomial ℂ) (j k : ℕ) (w z : ℂ) :
    moving P j (k+1) w z = moving P j k w z +
      (pd (j+k+1) P).eval z * (w-z)^(k+1) / (k+1).factorial := by
  unfold moving
  rw [Finset.sum_range_succ,add_assoc j k]

theorem pd_deriv {u : ℝ → ℂ} {v : ℂ} (hu : HasDerivAt u v x)
    (P : Polynomial ℂ) (j : ℕ) :
    HasDerivAt (fun t => (pd j P).eval (u t)) ((pd (j+1) P).eval (u x) * v) x := by
  rw [pd_succ]
  exact ((pd j P).hasDerivAt (u x)).comp x hu

theorem moving_deriv {u : ℝ → ℂ} {v : ℂ} (hu : HasDerivAt u v x)
    (P : Polynomial ℂ) (j k : ℕ) (w : ℂ) :
    HasDerivAt (fun t => moving P j k w (u t))
      ((pd (j+k+1) P).eval (u x) * v * (w-u x)^k / k.factorial) x := by
  induction k with
  | zero => simpa [moving] using pd_deriv hu P j
  | succ k ih =>
    simp_rw [moving_succ]
    have h := ih.add (((pd_deriv hu P (j+k+1)).mul
      ((hu.const_sub w).pow (k+1))).div_const (↑(k+1).factorial : ℂ))
    refine h.congr_deriv ?_
    rw [Nat.factorial_succ]
    have hk : (↑k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp only [Pi.pow_apply,Nat.cast_mul,Nat.add_sub_cancel,← add_assoc j k]
    field_simp
    ring

end Ensemble

