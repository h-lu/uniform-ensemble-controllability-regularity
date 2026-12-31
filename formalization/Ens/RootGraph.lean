module

public import Ens.PrimaryRange
public import Ens.Charts
public import Mathlib.Data.Multiset.Fintype

/-! The compact spectral graph and compact space of all enumerations with repetitions. -/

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

def graph (D : C(X,Square n)) := {p : X × ℂ | p.2 ∈ spectrum ℂ (op (D p.1))}

def roots (D : C(X,Square n)) (x) := (op (D x)).charpoly.roots

theorem charpoly_op (M : Square n) : (op M).charpoly = M.charpoly :=
  Matrix.charpoly_toLin _ (EuclideanSpace.basisFun _ _).toBasis

theorem graph_iff : (x,z) ∈ graph D ↔ z ∈ roots D x := by
  change z ∈ spectrum ℂ (op (D x)) ↔ _
  rw [← End.hasEigenvalue_iff_mem_spectrum,End.hasEigenvalue_iff_isRoot_charpoly,
    roots,mem_roots (op (D x)).charpoly_monic.ne_zero]

theorem graph_closed (D : C(X,Square n)) : IsClosed (graph D) := by
  have he : graph D = {p : X × ℂ | rootEqn 0 (D p.1,p.2) = 0} := by
    ext ⟨x,z⟩
    rw [graph_iff,roots,mem_roots (op (D x)).charpoly_monic.ne_zero,charpoly_op]
    rfl
  rw [he]
  exact isClosed_eq ((rootEqn_smooth 0).continuous.comp
    ((D.continuous.comp continuous_fst).prodMk continuous_snd)) continuous_const

theorem root_card (D : C(X,Square n)) (x) : (roots D x).card = n := by
  rw [roots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    LinearMap.charpoly_natDegree,finrank_euclideanSpace_fin]

theorem graph_fin (D : C(X,Square n)) (x) : {z | (x,z) ∈ graph D}.Finite := by
  simp only [graph_iff]
  exact (roots D x).toFinset.finite_toSet.subset (fun z hz => Multiset.mem_toFinset.mpr hz)

abbrev Enum (n : ℕ) := Fin n → ℂ

def bag (f : Enum n) : Multiset ℂ := Finset.univ.val.map f

def catalog (D : C(X,Square n)) := {p : X × Enum n | bag p.2 = roots D p.1}

theorem has_enum (D : C(X,Square n)) (x) : ∃ f, (x,f) ∈ catalog D := by
  let m := roots D x
  let e := (Fintype.equivFinOfCardEq (show Fintype.card m = n by
    rw [Multiset.card_coe]; exact root_card D x)).symm
  refine ⟨(fun i : m => (i : ℂ)) ∘ e.toEmbedding,?_⟩
  change Finset.univ.val.map _ = m
  rw [← Multiset.map_map,← Finset.map_val,Finset.map_univ_equiv,Multiset.map_univ_coe]

theorem enum_roots {f : Enum n} (h : (x,f) ∈ catalog D) (i) : (x,f i) ∈ graph D := by
  rw [graph_iff,← show bag f = roots D x from h]
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem catalog_iff (D : C(X,Square n)) (x) (f : Enum n) :
    (x,f) ∈ catalog D ↔ (op (D x)).charpoly = ∏ i, (Polynomial.X - C (f i)) := by
  have e : (∏ i, (Polynomial.X - C (f i))) =
      ((bag f).map (fun z => Polynomial.X - C z)).prod := by
    rw [bag,Multiset.map_map]; rfl
  rw [e]
  constructor
  · intro h
    rw [show bag f = _ from h]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (op (D x)).charpoly_monic
  · intro h
    change bag f = (op (D x)).charpoly.roots
    rw [h,roots_multiset_prod_X_sub_C]

theorem catalog_closed (D : C(X,Square n)) : IsClosed (catalog D) := by
  have he : catalog D = ⋂ z : ℂ, {p : X × Enum n |
      rootEqn 0 (D p.1,z) = ∏ i, (z - p.2 i)} := by
    ext ⟨x,f⟩
    rw [catalog_iff,charpoly_op,mem_iInter]
    simp only [mem_ofPred_eq,rootEqn,Function.iterate_zero_apply]
    constructor
    · intro h z
      simp [h,eval_prod]
    · intro h
      apply Polynomial.funext
      intro z
      simpa [eval_prod] using h z
  rw [he]
  refine isClosed_iInter fun z => isClosed_eq
    ((rootEqn_smooth 0).continuous.comp
      ((D.continuous.comp continuous_fst).prodMk continuous_const)) ?_
  exact continuous_finsetProd _ fun _ _ => continuous_const.sub ((continuous_apply _).comp continuous_snd)


variable [CompactSpace X]

theorem graph_bound (h : (x,z) ∈ graph D) : ‖z‖ ≤ ‖act D‖ := by
  obtain ⟨v,hv⟩ := (End.hasEigenvalue_iff_mem_spectrum.mpr
    (show z ∈ spectrum ℂ (op (D x)) from h)).exists_hasEigenvector
  have hle := ((act D (ContinuousMap.const X v)).norm_coe_le_norm x).trans
    ((act D).le_opNorm _)
  have he : act D (ContinuousMap.const X v) x = z • v := hv.apply_eq_smul
  have hconst : ‖ContinuousMap.const X v‖ ≤ ‖v‖ := (ContinuousMap.norm_le _
    (norm_nonneg _)).mpr fun _ => le_rfl
  rw [he,norm_smul] at hle
  exact le_of_mul_le_mul_right (hle.trans (mul_le_mul_of_nonneg_left hconst (norm_nonneg _))) (norm_pos_iff.mpr hv.2)

theorem graph_compact (D : C(X,Square n)) : IsCompact (graph D) :=
  (isCompact_univ.prod (isCompact_closedBall 0 ‖act D‖)).of_isClosed_subset
    (graph_closed D) fun _ h => ⟨mem_univ _,mem_closedBall_zero_iff.mpr (graph_bound h)⟩

theorem catalog_compact (D : C(X,Square n)) : IsCompact (catalog D) := by
  refine (isCompact_univ.prod (isCompact_closedBall (0 : Enum n) ‖act D‖)).of_isClosed_subset
    (catalog_closed D) ?_
  rintro ⟨x,f⟩ h
  refine ⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩
  change ‖f‖ ≤ ‖act D‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (act D))).mpr fun i => graph_bound (enum_roots h i)

end Primary
end Ensemble

