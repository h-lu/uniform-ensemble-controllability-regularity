module

public import Ens.GenericRange

/-! Approximation requests in a separable metric family. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Filter Topology TopologicalSpace Metric

theorem generic_requests {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [SeparableSpace Y] {P : X → Y → ℝ → Prop}
    (ho : ∀ y ε, 0 < ε → IsOpen {x | P x y ε})
    (hd : ∀ y ε, 0 < ε → Dense {x | P x y ε})
    (hm : ∀ x y y' ε δ, 0 < δ → dist y y' + δ < ε → P x y' δ → P x y ε) :
    ∀ᶠ x in residual X, ∀ y ε, 0 < ε → P x y ε := by
  rcases isEmpty_or_nonempty Y with h|h
  · exact Eventually.of_forall fun _ y => isEmptyElim y
  obtain ⟨d,hd'⟩ := exists_dense_seq Y
  let δ n := 1/((n:ℕ)+1 : ℝ)
  have hδ n : 0 < δ n := by unfold δ; positivity
  have h : ∀ᶠ x in residual X, ∀ i n, P x (d i) (δ n) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun n =>
      residual_of_dense_open (ho _ _ (hδ _)) (hd _ _ (hδ _))
  filter_upwards [h] with x hx
  intro y ε he
  obtain ⟨i,hi⟩ := hd'.exists_dist_lt y (half_pos he)
  obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (half_pos he))).exists
  exact hm x y (d i) ε (δ n) (hδ _)
    ((add_lt_add hi hn).trans_eq (add_halves _)) (hx i n)

theorem open_exists_fixed {X I : Type*} [TopologicalSpace X] (P : X → I → Prop)
    (h : ∀ i, IsOpen {x | P x i}) : IsOpen {x | ∃ i, P x i} := by
  rw [show {x | ∃ i, P x i} = ⋃ i, {x | P x i} by ext; simp]
  exact isOpen_iUnion h

end Ensemble

