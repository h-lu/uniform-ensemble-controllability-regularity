module

public import Ens.FiberSpace
public import Ens.Direction

/-! Hypotheses on a retained graph and their consequences for row dimension. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

variable {Γ Λ : Set (X × ℂ)} {ρ : Prop} {x : X} {M : ℝ}

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

def SymGraph (ρ : Prop) (Γ : Set (X × ℂ)) := ρ → ∀ x z, (x,z) ∈ Γ → (x,conj z) ∈ Γ

def RankAt (D : C(X,Square n)) (Γ : Set (X × ℂ)) (z) (B : Tuple X n m) :=
  ∀ ℓ ∈ rowAt D Γ z, (∀ i, ℓ (B i) = 0) → ℓ = 0

def width (D : C(X,Square n)) (Γ : Set (X × ℂ)) (z) := finrank ℂ (rowAt D Γ z)

structure Size (D : C(X,Square n)) (Γ : Set (X × ℂ)) (m : ℕ) : Prop where
  samples : ∀ z, {x | (x,z) ∈ Γ}.Finite
  rows : ∀ z, Module.Finite ℂ (rowAt D Γ z)
  bound : ∀ z, width D Γ z ≤ m

structure Setting (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (L m : ℕ) : Prop where
  compact : IsCompact Γ
  sub : Γ ⊆ graph D
  drift : RealDrift ρ D
  sym : SymGraph ρ Γ
  positive : 0 < L
  inputs : 0 < m
  size : Size D Γ m
  reg : ∃ M, Regular D Γ Γ L M
  enough : ∀ x, Enough (op (D x)) L

theorem Size.width_le (h : Size D Γ m) (hg : Λ ⊆ Γ) (z : ℂ) :
    width D Λ z ≤ width D Γ z := by
  let := h.rows z
  exact Submodule.finrank_mono (row_mono hg)

theorem Size.restrict (h : Size D Γ m) (hg : Λ ⊆ Γ) : Size D Λ m := by
  refine ⟨fun z => (h.samples z).subset (fun _ h => hg h),fun z => ?_,
    fun z => (h.width_le hg z).trans (h.bound z)⟩
  let := h.rows z
  apply Submodule.finiteDimensional_of_le (K := ℂ) (V := ProfileDual X n) (S₂ := rowAt D Γ z)
  exact row_mono hg

omit [CompactSpace X] in
theorem finite_bound (hm : maxMultiplicity ι A ≤ m) (z : ℂ) : (fiber ι A z).Finite := by
  by_cases hz : z ∈ spectralSet ι A
  · exact finite_fiber ι A hz (hm.trans_lt (by simp))
  exact Set.not_nonempty_iff_eq_empty.mp hz ▸ finite_empty

theorem width_graph (hD : ∀ x, D x = (A x).map ι) (hf : (fiber ι A z).Finite) :
    (width D (graph D) z : ℕ∞) = multiplicity ι A z := by
  rw [width,rowAt_eq hD hf,rowSubspace_dim]

theorem size_graph (hD : ∀ x, D x = (A x).map ι) (hm : maxMultiplicity ι A ≤ m) :
    Size D (graph D) m := by
  refine ⟨fun z => (finite_bound hm z).subset fun _ hx => (graph_eq hD).mp hx,fun z => ?_,
    fun z => ?_⟩
  · rw [rowAt_eq hD (finite_bound hm z)]
    exact Module.Finite.range _
  rw [← ENat.natCast_le_natCast,width_graph hD (finite_bound hm z)]
  by_cases hz : z ∈ spectralSet ι A
  · exact (multiplicity_le_max ι A hz).trans hm
  have he : fiber ι A z = ∅ := not_nonempty_iff_eq_empty.mp hz
  simp [multiplicity,he]

theorem rank_of_joint (hD : ∀ x, D x = (A x).map ι) (hj : JointAt ι A (ofColumns B) z) :
    RankAt D (graph D) z B := by
  intro ℓ hℓ h
  apply hj.2 (rows_le_left hD hj.1 hℓ) (rows_le_left hD hj.1
    (Submodule.zero_mem (rowAt D (graph D) z)))
  funext i
  simpa [testInput,column_ofColumns] using h i

omit [CompactSpace X] in
theorem real_order (h : RealDrift ρ D) (hr : ρ) (x : X) (z : ℂ) :
    (op (D x)).charpoly.rootMultiplicity (conj z) = (op (D x)).charpoly.rootMultiplicity z := by
  have hm : (D x).map (starRingEnd ℂ) = D x := Matrix.ext (h hr x)
  rw [charpoly_op,eq_rootMultiplicity_map (p := (D x).charpoly)
    (starRingEnd ℂ).injective z,← Matrix.charpoly_map,hm]

omit [CompactSpace X] in
theorem sym_graph (h : RealDrift ρ D) : SymGraph ρ (graph D) := by
  intro hr x z hz
  have hp := (show (x,z) ∈ levelGraph D 1 by rwa [level_one]).2
  rw [graph_iff,roots,mem_roots (op (D x)).charpoly_monic.ne_zero,
    ← rootMultiplicity_pos (op (D x)).charpoly_monic.ne_zero,real_order h hr]
  exact hp

omit [CompactSpace X] in
theorem sym_level (h : RealDrift ρ D) (k) : SymGraph ρ (levelGraph D k) :=
  fun hr x z hz => ⟨sym_graph h hr _ _ hz.1,hz.2.trans_eq (real_order h hr x z).symm⟩

theorem Setting.active (h : Setting D Γ ρ L m) : ∃ M, Active D Γ ∅ Γ L M := by
  obtain ⟨M,hM⟩ := h.reg
  exact ⟨M,h.sub,union_empty _,h.compact,isCompact_empty,hM,h.enough⟩

end Primary
end Ensemble
