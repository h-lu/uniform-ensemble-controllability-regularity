module

public import Ens.Cover
public import FixedPoint.Brouwer.Ball
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Ens.Grid

/-! Finite-to-one maps on a ball in Euclidean space, as used in §10. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric

universe v

variable {k : ℕ} {X : Type u} [MetricSpace X] {I : Type v}

/-- A finite union of hulls of at most k points has dense complement in k dimensions. -/
theorem avoid_small_hulls [Finite I] (p : I → Vec ℝ k) :
    Dense {x : Vec ℝ k | ∀ s : Finset I, s.card ≤ k → x ∉ convexHull ℝ (p '' (s : Set I))} := by
  let T := fun s : {s : Finset I // s.card ≤ k} => convexHull ℝ (p '' (s.val : Set I))
  have ho (s) : IsOpen (T s)ᶜ :=
    ((s.val.finite_toSet.image p).isCompact_convexHull ℝ).isClosed.isOpen_compl
  have hd (s) : Dense (T s)ᶜ := by
    suffices h : interior (T s) = ∅ by rw [dense_iff_closure_eq,closure_compl,h,compl_empty]
    by_contra h
    have hn : (s.val : Set I).encard ≤ (Module.finrank ℝ (Vec ℝ k) : ℕ∞) := by
      rw [encard_coe_eq_coe_finsetCard,finrank_euclideanSpace_fin]
      exact_mod_cast s.property
    exact affineSpan_image_ne_top_of_encard_le_finrank ℝ hn p
      (affineSpan_eq_top_of_nonempty_interior (nonempty_iff_ne_empty.mpr h))
  exact (dense_iInter_of_isOpen ho hd).mono (fun x hx s hs => mem_iInter.mp hx ⟨s,hs⟩)

theorem close_to_id_covers {a : Vec ℝ k} {R : ℝ} (hR : 0 < R)
    (g : C(↥(closedBall a R), Vec ℝ k))
    (h : ∀ x, dist (g x) (x : Vec ℝ k) < R/2) : ball a (R/2) ⊆ range g := by
  intro y hy
  let D := closedBall a R
  let G := Function.extend (Subtype.val : D → Vec ℝ k) g 0
  have he (x : D) : G x = g x := Subtype.val_injective.extend_apply _ _ _
  have hc : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr (fun x => (he x).symm)
  let F := fun x => (x - G x) + y
  have hmaps : MapsTo F D D := by
    intro x hx
    have hg := h ⟨x,hx⟩
    rw [← he] at hg
    change dist (G x) x < R/2 at hg
    have hn : dist (F x) y < R/2 := by
      simpa [F,dist_eq_norm,norm_sub_rev] using hg
    exact (dist_triangle (F x) y a).trans (by linarith [mem_ball.mp hy])
  obtain ⟨x,hx,hf⟩ := Brouwer.exists_fixedPoint_closedBall hR.le hmaps
    ((continuousOn_id.sub hc).add continuousOn_const)
  refine ⟨⟨x,hx⟩, ?_⟩
  rw [← he]
  change G x = y
  change x - G x + y = x at hf
  have hh : x + (y - G x) = x + (0 : Vec ℝ k) := by
    rw [add_zero]
    exact (show x + (y - G x) = x - G x + y by abel).trans hf
  exact (sub_eq_zero.mp (add_left_cancel hh)).symm

/-- A sufficiently fine cover of a Euclidean ball requires more than k colors. -/
theorem no_ball_cover {a : Vec ℝ k} {R : ℝ} (hR : 0 < R)
    (C : FineCover (univ : Set ↥(closedBall a R)) k (R/2) I) : False := by
  let Y := ↥(closedBall a R)
  have hcover : (univ : Set Y) ⊆ ⋃ i, C.cell i :=
    fun x hx => mem_iUnion.mpr (C.covers x hx)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover C.cell C.isOpen hcover
  let U := fun i : s => C.cell i
  have hu : univ ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,he⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U (fun _ => C.isOpen _) hu
  have hmem (x : Y) (i : s) (hi : i ∈ ρ.finsupport x) : x ∈ U i :=
    hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
  have hp (i : s) : ∃ p : Vec ℝ k, ∀ x ∈ U i, dist p (x : Vec ℝ k) < R/2 := by
    by_cases hi : (U i).Nonempty
    · obtain ⟨p,hp⟩ := hi
      exact ⟨p,fun x hx => C.mesh _ _ hp _ hx⟩
    · exact ⟨0,fun x hx => (hi ⟨x,hx⟩).elim⟩
  choose p hp using hp
  let g : C(Y,Vec ℝ k) :=
    ⟨fun x => ∑ᶠ i, ρ i x • p i, ρ.continuous_finsum_smul
      (g := fun i _ => p i) (fun _ _ _ => continuousAt_const)⟩
  have hg (x : Y) : g x = ∑ i ∈ ρ.finsupport x, ρ i x • p i :=
    (ρ.sum_finsupport_smul_eq_finsum (fun i _ => p i)).symm
  have hclose (x : Y) : dist (g x) (x : Vec ℝ k) < R/2 := by
    rw [hg]
    exact (convex_ball (x : Vec ℝ k) (R/2)).sum_mem (fun i _ => ρ.nonneg i x)
      (ρ.sum_finsupport (mem_univ x)) (fun i hi => hp i _ (hmem _ _ hi))
  obtain ⟨y,hy,hy'⟩ := (avoid_small_hulls p).inter_open_nonempty _ isOpen_ball
    ⟨a,mem_ball_self (half_pos hR)⟩
  obtain ⟨x,rfl⟩ := close_to_id_covers hR g hclose hy
  have hcard : (ρ.finsupport x).card ≤ k := by
    simpa using Finset.card_le_card_of_injOn (fun i : s => C.color i)
      (t := Finset.univ) (s := ρ.finsupport x) (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj he => Subtype.ext (C.inj x (mem_univ _) _ _ (hmem x i hi) (hmem x j hj) he))
  apply hy' (ρ.finsupport x) hcard
  rw [hg]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => ρ.nonneg i x)
    (ρ.sum_finsupport (mem_univ x)) fun i hi => subset_convexHull ℝ _ (mem_image_of_mem _ hi)

theorem finite_to_one_dimension {a : Vec ℝ k} {R : ℝ} (hR : 0 < R) (hk : 2 ≤ k)
    (f : C(↥(closedBall a R),ℂ)) (hf : ∀ z, {x | f x = z}.Finite) :
    k = 2 ∧ (interior (range f)).Nonempty := by
  by_contra h
  have hd : 3 ≤ k ∨ interior (range f) = ∅ := by
    by_cases hh : 3 ≤ k
    · exact Or.inl hh
    exact Or.inr (not_nonempty_iff_eq_empty.mp fun he => h ⟨by omega,he⟩)
  obtain ⟨J,⟨C⟩⟩ := FineCover.pullback f hf (half_pos hR)
    (Grid.fine_planar (isCompact_range f.continuous).isClosed hk hd)
  exact no_ball_cover hR C

end Ensemble

