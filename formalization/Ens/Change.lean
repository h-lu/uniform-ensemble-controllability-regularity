module

public import Ens.Annihilator

/-! A single polynomial column replacement, a special case of the change of columns in §2. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Polynomial
variable [CompactSpace X]

theorem poly_transport (A : C(X,Mat K n n)) (B : C(X,Mat K n m))
    {l : ℕ} {U : C(X,Mat K n l)} (q : Polynomial K)
    (h : ∀ i, aeval (act A) q (column B i) ∈ krylov A U)
    (f : C(X,Vec K n)) (hf : f ∈ krylov A B) : aeval (act A) q f ∈ krylov A U := by
  rw [← generated_eq_krylov] at hf
  obtain ⟨p,rfl⟩ := hf
  rw [generate_apply, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm q, map_mul, mul_apply_eq_comp]
  exact poly_mem_krylov A U (h i) _

theorem poly_change_columns (A : C(X,Mat K n n)) (B : C(X,Mat K n m))
    {j : Fin m} {U : C(X,Mat K n m)} (p : Fin m → Polynomial K)
    (hj : column U j = generate A B p) (hi : ∀ i, i ≠ j → column U i = column B i) :
    ∀ i, aeval (act A) (p j) (column B i) ∈ krylov A U := by
  have hh (i) (h : i ≠ j) (q : Polynomial K) :
      aeval (act A) q (column B i) ∈ krylov A U := by
    rw [← hi i h]
    exact poly_mem_krylov A U (column_mem A U _) _
  intro i
  by_cases he : i = j
  · subst i
    have hsum : generate A B p ∈ krylov A U := hj ▸ column_mem A U j
    rw [generate_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
    exact (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun i h =>
      hh i (Finset.mem_erase.mp h).1 (p i))).mp hsum
  · exact hh _ he _

variable {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)} {j : Fin m}

theorem controllable_change (hc : Controllable D B)
    {p : Fin m → Polynomial ℂ} {U : C(X,Mat ℂ n m)}
    (hj : column U j = generate D B p) (hi : ∀ i, i ≠ j → column U i = column B i)
    (hp : p j ≠ 0) (hr : ∀ z ∈ (p j).roots, ¬ ∃ ℓ, Extracts D B j z ℓ) :
    Controllable D U := by
  apply controllable_of_poly (p j) hp
  · intro L hL f
    have hz : L.comp (aeval (act D) (p j)) = 0 :=
      annihilator_zero hc fun g hg =>
        hL _ (poly_transport D B _ (poly_change_columns D B p hj hi) g hg)
    exact DFunLike.congr_fun hz f
  · intro z hz L hL he
    have hzero (i) (h : i ≠ j) : L (column B i) = 0 := by
      rw [← hi i h]
      exact hL _ (column_mem D U i)
    by_cases h : L (column B j) = 0
    · apply eigen_ext hc he (p := 0) (by simp)
      funext i
      change L (column B i) = 0
      exact if h' : i = j then h' ▸ h else hzero i h'
    · exfalso
      apply hr z hz
      let c := (L (column B j))⁻¹
      refine ⟨c • L, extracts_of_eigen (fun f => ?_) (fun i => ?_)⟩
      · change c * L (act D f) = z * (c * L f)
        rw [he, mul_left_comm]
      · change c * L (column B i) = _
        by_cases h' : i = j
        · subst i; simp [c, h]
        · simp [hzero i h', Ne.symm h']

end Ensemble

