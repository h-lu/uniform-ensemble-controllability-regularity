module

public import Ens.Necessary
public import Ens.ClosureDual
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Annihilators and polynomial changes of the input columns. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Polynomial

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

theorem pow_act_mem_krylov (A : C(X,Mat K n n)) (B : C(X,Mat K n m))
    {f : C(X,Vec K n)} (hf : f ∈ krylov A B) (k : ℕ) :
    act (A^k) f ∈ krylov A B := by
  induction k with
  | zero => rwa [pow_zero, act_one]
  | succ k ih =>
    rw [pow_succ', act_mul]
    exact act_mem_krylov A B ih

theorem poly_mem_krylov (A : C(X,Mat K n n)) (B : C(X,Mat K n m))
    {f : C(X,Vec K n)} (hf : f ∈ krylov A B) (p : Polynomial K) :
    aeval (act A) p f ∈ krylov A B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply]; exact Submodule.add_mem _ hp hq
  | monomial k c =>
    rw [aeval_mono]
    exact Submodule.smul_mem _ _ (pow_act_mem_krylov A B hf k)

variable {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)} {j : Fin m}

theorem annihilator_zero (hc : Controllable D B) {L : ProfileDual X n}
    (h : ∀ f ∈ krylov D B, L f = 0) : L = 0 :=
  DFunLike.ext' (Continuous.ext_on ((controllable_iff_dense D B).mp hc) L.continuous
    (0 : ProfileDual X n).continuous (fun _ hf => h _ hf))

theorem controllable_of_annihilator
    (h : ∀ L : ProfileDual X n, (∀ f ∈ krylov D B, L f = 0) → L = 0) : Controllable D B :=
  (controllable_iff D B).mpr (submodule_dense_of_dual _ h)

/-- If the annihilator is killed by a polynomial, all possible eigenvalues
of that annihilator are among the roots of that polynomial. -/
theorem controllable_of_poly (q : Polynomial ℂ) (hq : q ≠ 0)
    (hpoly : ∀ L : ProfileDual X n, (∀ f ∈ krylov D B, L f = 0) →
      ∀ f, L (aeval (act D) q f) = 0)
    (he : ∀ z ∈ q.roots, ∀ L : ProfileDual X n, (∀ f ∈ krylov D B, L f = 0) →
      (∀ f, L (act D f) = z * L f) → L = 0) : Controllable D B := by
  let P := fun s : Multiset ℂ => (s.map fun z => Polynomial.X - C z).prod
  have hi (s : Multiset ℂ) (hs : ∀ z ∈ s, z ∈ q.roots) (L : ProfileDual X n)
      (hL : ∀ f ∈ krylov D B, L f = 0) (hP : ∀ f, L (aeval (act D) (P s) f) = 0) : L = 0 := by
    induction s using Multiset.induction_on generalizing L with
    | empty =>
      ext f
      simpa [P, one_apply_eq_self] using hP f
    | cons z s ih =>
      let H := L.comp (act D) - z • L
      have hH : ∀ f ∈ krylov D B, H f = 0 := by
        intro f hf
        change L (act D f) - z * L f = 0
        rw [hL _ (act_mem_krylov D B hf), hL f hf, mul_zero, sub_self]
      have hPH (f) : H (aeval (act D) (P s) f) = 0 := by
        have hp := hP f
        rw [show P (z ::ₘ s) = (Polynomial.X - C z) * P s by simp [P],
          map_mul, map_sub, aeval_X, aeval_C, mul_apply_eq_comp, sub_apply,
          ContinuousLinearMap.algebraMap_apply, map_sub, map_smul] at hp
        exact hp
      have hzero := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha)) H hH hPH
      apply he z (hs z (Multiset.mem_cons_self _ _)) L hL
      intro f
      exact sub_eq_zero.mp (show H f = 0 from DFunLike.congr_fun hzero f)
  apply controllable_of_annihilator
  intro L hL
  apply hi q.roots (fun _ h => h) L hL
  intro f
  have hp := hpoly L hL f
  rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, aeval_C, mul_apply_eq_comp,
    ContinuousLinearMap.algebraMap_apply, map_smul, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_left (leadingCoeff_ne_zero.mpr hq)

end Ensemble

