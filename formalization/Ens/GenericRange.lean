module

public import Ens.GenericTools

/-! A reusable Baire criterion with separate parameters for each approximation request. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric TopologicalSpace
variable {U V : Type*} [MetricSpace U] [MetricSpace V] [SecondCountableTopology V]
  [BaireSpace U] {I : Type*}

theorem generic_range (f : I → U → V) (hc : ∀ i, Continuous (f i))
    (ha : ∀ u : U, ∀ v : V, ∀ ε : ℝ, 0 < ε →
      ∃ w : U, dist w u < ε ∧ ∃ i, dist (f i w) v < ε) :
    Dense {u | DenseRange (fun i => f i u)} := by
  let T := countableBasis V
  let _ : Countable T := (countable_countableBasis _).to_subtype
  let P (D : T) (u : U) := ∃ i, f i u ∈ (D : Set V)
  have ho (D) : IsOpen {u | P D u} := by
    rw [show {u | P D u} = ⋃ i, f i ⁻¹' (D : Set V) by ext; simp [P]]
    exact isOpen_iUnion fun i => (isOpen_of_mem_countableBasis D.2).preimage (hc i)
  have hd (D) : Dense {u | P D u} := by
    obtain ⟨v,hv⟩ := nonempty_of_mem_countableBasis D.2
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (isOpen_of_mem_countableBasis D.2) v hv
    intro u
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨w,hw,i,hi⟩ := ha u v _ (lt_min hr he)
    exact ⟨w,⟨i,h (lt_of_lt_of_le hi (min_le_left _ _))⟩,(dist_comm _ _).trans_lt (hw.trans_le (min_le_right _ _))⟩
  refine (dense_all ho hd).mono fun u hu => (isBasis_countableBasis _).dense_iff.mpr ?_
  intro D hD _
  obtain ⟨i,hi⟩ := hu ⟨D,hD⟩
  exact ⟨_,hi,i,rfl⟩

end Ensemble

