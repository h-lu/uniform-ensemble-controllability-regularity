module

public import Ens.Charts
public import Ens.Dimension
public import Ens.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real

/-! Selecting a branch on a genuine ambient open patch. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric

theorem interior_of_closed_cover {Y I : Type*} [TopologicalSpace Y] [BaireSpace Y]
    [Countable I] {S : Set Y} (hs : (interior S).Nonempty) (U : I → Set Y)
    (ho : ∀ i, IsClosed (U i)) (hc : ∀ x ∈ S, ∃ i, x ∈ U i) :
    ∃ i, (interior (U i)).Nonempty := by
  by_contra! h
  have hd (i : I) : Dense (U i)ᶜ := dense_compl_of_interior_empty (h i)
  have he := dense_iInter_of_isOpen (fun i => (ho i).isOpen_compl) hd
  obtain ⟨x,hx,hx'⟩ := he.inter_open_nonempty _ isOpen_interior hs
  obtain ⟨i,hi⟩ := hc x (interior_subset hx)
  exact mem_iInter.mp hx' i hi

variable {n k : ℕ} {S : Set (Vec ℝ k)}

/-- A branch on a set of nonempty ambient interior. The branch function on matrix
space is smooth on a neighborhood of every retained matrix. -/
theorem choose_branch (hS : IsCompact S) (hi : (interior S).Nonempty)
    (D : C(S,Mat ℂ n n)) {W : Set ℂ} (hW : IsClosed W)
    (he : ∀ x : S, ∃ z ∈ W, (D x).charpoly.IsRoot z) :
    ∃ P : RootPatch n W, (interior (Subtype.val '' (D ⁻¹' P.domain))).Nonempty := by
  have _ := isCompact_iff_compactSpace.mp hS
  obtain ⟨I,hI,P,hP⟩ := root_patches n hW
  let U := fun i => Subtype.val '' (D ⁻¹' (P i).domain)
  have ho (i) : IsClosed (U i) :=
    (((P i).compact.isClosed.preimage D.continuous).isCompact.image continuous_subtype_val).isClosed
  have hc (x) (hx : x ∈ S) : ∃ i, x ∈ U i := by
    obtain ⟨i,hi⟩ := hP _ (he ⟨x,hx⟩)
    exact ⟨i,⟨x,hx⟩,hi,rfl⟩
  obtain ⟨i,hi⟩ := interior_of_closed_cover hi U ho hc
  exact ⟨P i,hi⟩

theorem complex_root (hn : 0 < n) (M : Mat ℂ n n) : ∃ z ∈ (univ : Set ℂ), M.charpoly.IsRoot z := by
  obtain ⟨z,hz⟩ := Complex.exists_root (f := M.charpoly) (by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast hn)
  exact ⟨z,mem_univ _,hz⟩

theorem real_root (hn : Odd n) (M : Mat ℝ n n) :
    ∃ z ∈ {z : ℂ | z.im = 0}, (M.map Complex.ofRealHom).charpoly.IsRoot z := by
  obtain ⟨t,ht⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := M.charpoly)
    (by simpa using hn)
  refine ⟨t,Complex.ofReal_im _,?_⟩
  rw [Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map]
  change Polynomial.eval₂ _ (Complex.ofRealHom t) _ = _
  rw [Polynomial.eval₂_at_apply, ht.eq_zero, map_zero]

theorem branch_finite_to_one (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hk : 2 ≤ k) (D : C(S,Mat ℂ n n)) {W : Set ℂ} (hW : IsClosed W)
    (he : ∀ x : S, ∃ z ∈ W, (D x).charpoly.IsRoot z)
    (hf : ∀ z : ℂ, {x | (D x).charpoly.IsRoot z}.Finite) :
    k = 2 ∧ (interior (W ∩ {z | ∃ x : S, (D x).charpoly.IsRoot z})).Nonempty := by
  obtain ⟨P,hP⟩ := choose_branch hS hi D hW he
  obtain ⟨a,ha⟩ := hP
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let T := closedBall a R
  have hST : T ⊆ S := hsub.trans (image_subset_iff.mpr (fun x _ => x.property))
  let g := Set.inclusion hST
  have hmem (x : T) : D (g x) ∈ P.domain := by
    obtain ⟨b,hb,he⟩ := hsub x.property
    have he' : b = g x := Subtype.ext he
    exact he' ▸ hb
  let f : C(T,ℂ) := ⟨fun x => P.branch (D (g x)), continuous_iff_continuousAt.mpr fun x =>
    (P.smooth _ (hmem x)).continuousAt.comp (f := D ∘ g)
      (D.continuous.comp (continuous_inclusion hST)).continuousAt⟩
  have hfin (z) : {x | f x = z}.Finite := by
    apply ((hf z).preimage (Set.inclusion_injective hST).injOn).subset
    rintro x (hx : f x = z)
    rw [← hx]
    exact P.root _ (hmem x)
  obtain ⟨hk',hg⟩ := finite_to_one_dimension hR hk f hfin
  refine ⟨hk',hg.mono (interior_mono ?_)⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨P.mem _ (hmem x),g x,P.root _ (hmem x)⟩

end Ensemble

