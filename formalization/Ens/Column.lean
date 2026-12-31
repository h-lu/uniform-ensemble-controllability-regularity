module

public import Ens.Control
public import Ens.Spectral

/-! Column description of the polynomial module and changing the width. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

theorem vec_sum (v : Vec K m) :
    ∑ j, v j • EuclideanSpace.single j (1:K) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin m) K).sum_repr v

/-- Assemble continuous columns. -/
def ofColumns (c : Fin m → C(X, Vec K n)) : C(X, Mat K n m) :=
  ⟨fun x => Matrix.of fun i j => c j x i, continuous_matrix fun i j =>
    (PiLp.continuous_apply 2 _ i).comp (c j).continuous⟩

variable [CompactSpace X] (A : C(X, Mat K n n)) (B : C(X, Mat K n m))

/-- The j-th input column. -/
def column (j : Fin m) := input B (EuclideanSpace.single j 1)

@[simp] theorem column_apply (j : Fin m) (x : X) (i : Fin n) : column B j x i = B x i j := by
  change ((B x) *ᵥ Pi.single j 1) i = B x i j
  rw [Matrix.mulVec_single_one]
  rfl

@[simp] theorem column_ofColumns (c : Fin m → C(X, Vec K n)) : column (ofColumns c) = c := by
  funext j
  ext x i
  rw [column_apply]
  rfl

@[simp] theorem ofColumns_column : ofColumns (column B) = B := by
  ext x i j
  exact column_apply B j x i

theorem input_eq_sum (v : Vec K m) : input B v = ∑ j, v j • column B j := by
  conv_lhs => rw [← vec_sum v]
  simp only [map_sum, map_smul, column]

theorem column_mem (j : Fin m) : column B j ∈ krylov A B := by
  simpa only [column, orbit, pow_zero, act_one] using
    orbit_mem A B 0 (EuclideanSpace.single j 1)

theorem orbit_eq_sum (k : ℕ) (v : Vec K m) :
    orbit A B k v = ∑ j, v j • act (A^k) (column B j) := by
  simp only [orbit, input_eq_sum, map_sum, map_smul]

theorem krylov_le_iff_column {S : Submodule K C(X, Vec K n)} :
    krylov A B ≤ S ↔ ∀ (k : ℕ) (j : Fin m), act (A^k) (column B j) ∈ S := by
  rw [krylov_le_iff]
  refine ⟨fun h k j => h k (EuclideanSpace.single j 1), fun h k v => ?_⟩
  rw [orbit_eq_sum]
  exact S.sum_mem fun j _ => S.smul_mem _ (h k j)

theorem krylov_eq_column : krylov A B =
    Submodule.span K {f | ∃ (k : ℕ) (j : Fin m), f = act (A^k) (column B j)} := by
  apply le_antisymm
  · exact (krylov_le_iff_column A B).mpr fun k j => Submodule.subset_span ⟨k,j,rfl⟩
  · apply Submodule.span_le.mpr
    rintro f ⟨k,j,rfl⟩
    exact (krylov_le_iff_column A B).mp le_rfl k j

theorem act_mem_krylov {f : C(X, Vec K n)} (hf : f ∈ krylov A B) :
    act A f ∈ krylov A B := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,v,rfl⟩ := h
    rw [← orbit_succ]
    exact orbit_mem A B _ _
  | zero => rw [map_zero]; exact (krylov A B).zero_mem
  | add _ _ _ _ h g => rw [map_add]; exact (krylov A B).add_mem h g
  | smul c _ _ h => rw [map_smul]; exact (krylov A B).smul_mem c h

theorem act_mem_closure {f : C(X, Vec K n)} (hf : f ∈ (krylov A B).topologicalClosure) :
    act A f ∈ (krylov A B).topologicalClosure :=
  closure_minimal (t := (act A) ⁻¹' ((krylov A B).topologicalClosure : Set C(X,Vec K n)))
    (fun _ h => (krylov A B).le_topologicalClosure (act_mem_krylov A B h))
    ((krylov A B).isClosed_topologicalClosure.preimage (act A).continuous) hf

theorem controllable_of_columns {l : ℕ} {D : C(X, Mat K n l)}
    (h : Controllable A B)
    (hc : ∀ j, column B j ∈ (krylov A D).topologicalClosure) : Controllable A D := by
  rw [controllable_iff] at h ⊢
  apply top_unique
  rw [← h]
  apply Submodule.topologicalClosure_minimal _ _ (krylov A D).isClosed_topologicalClosure
  rw [krylov_le_iff_column]
  intro k j
  induction k with
  | zero => simpa only [pow_zero, act_one] using hc j
  | succ k ih =>
    rw [pow_succ', act_mul]
    exact act_mem_closure A D ih

theorem controllable_widen {l : ℕ} (h : Controllable A B) (hml : m ≤ l) :
    ∃ D : C(X, Mat K n l), Controllable A D := by
  let e := Fin.castLEEmb hml
  let c := Function.extend e (column B) 0
  let D := ofColumns c
  refine ⟨D, controllable_of_columns A B h fun j => ?_⟩
  have he : column D (e j) = column B j := by
    rw [show D = ofColumns c from rfl, column_ofColumns]
    exact e.injective.extend_apply (column B) 0 j
  rw [← he]
  exact (krylov A D).le_topologicalClosure (column_mem A D _)

theorem minInputs_le_iff (hm : 0 < m) :
    minInputs A ≤ m ↔ ∃ B : C(X, Mat K n m), Controllable A B := by
  constructor
  · intro h
    obtain ⟨l,_,hl,U,hU⟩ := minInputs_attained A (h.trans_lt (ENat.natCast_lt_top _))
    rw [hl] at h
    exact controllable_widen A U hU (ENat.natCast_le_natCast.mp h)
  · rintro ⟨U,hU⟩
    exact minInputs_le A hm hU

end Ensemble

