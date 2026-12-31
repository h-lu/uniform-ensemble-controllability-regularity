module

public import Ens.Heights

/-! Extension in convex sets and relative approximation into open sets. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

variable {T : Type*} [MetricSpace T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {K : Set T}
  {ε δ : ℝ} {a b : E}

section
variable [CompleteSpace E] [ParacompactSpace T]
theorem extend_closed {S : Type*} [TopologicalSpace S] {e : S → T}
    (he : IsClosedEmbedding e) (f : C(S,E)) (hn : A.Nonempty) (hc : IsClosed A)
    (hv : Convex ℝ A) (hf : ∀ s, f s ∈ A) :
    ∃ g : C(T,E), (∀ t, g t ∈ A) ∧ ∀ s, g (e s) = f s := by
  let W (t : T) := {y | y ∈ A ∧ ∀ s, e s = t → y = f s}
  have w (s) : W (e s) = {f s} := by
    ext y
    exact ⟨fun hy => hy.2 s rfl,fun h => h.symm ▸
      (show f s ∈ W (e s) from ⟨hf s,fun r h => congrArg f (he.injective h).symm⟩)⟩
  have w' (t) (ht : t ∉ range e) : W t = A := by
    ext y
    exact ⟨And.left,fun h => ⟨h,fun s hs => (ht ⟨s,hs⟩).elim⟩⟩
  have hw : LowerHemicontinuous W := by
    apply lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr
    intro U hu
    by_cases h : (A ∩ U).Nonempty
    · convert (he.isClosedMap _ (hu.isClosed_compl.preimage f.continuous)).isOpen_compl using 1
      ext t
      by_cases ht : t ∈ range e
      · obtain ⟨s,rfl⟩ := ht
        simp [w,he.injective.eq_iff]
      · exact iff_of_true (by simpa [w' t ht] using h)
          (fun ⟨s,_,hs⟩ => ht ⟨s,hs⟩)
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun t ⟨y,hy,hy'⟩ => h ⟨y,hy.1,hy'⟩
  have hw' (t) : (W t).Nonempty ∧ Convex ℝ (W t) ∧ IsClosed (W t) := by
    by_cases ht : t ∈ range e
    · obtain ⟨s,rfl⟩ := ht
      rw [w]
      exact ⟨singleton_nonempty _,convex_singleton _,isClosed_singleton⟩
    · rw [w' t ht]
      exact ⟨hn,hv,hc⟩
  obtain ⟨g,hg,hg'⟩ := hw.exists_continuous_selection (fun t => (hw' t).1)
    (fun t => (hw' t).2.1) (fun t => (hw' t).2.2)
  exact ⟨⟨g,hg⟩,fun t => (hg' t).1,fun s => (hg' _).2 s rfl⟩

theorem extend_on (h : IsClosed K) {f : T → E} (hf : ContinuousOn f K) :
    ∃ g : C(T,E), EqOn g f K := by
  obtain ⟨g,_,hg⟩ := extend_closed (IsClosedEmbedding.subtypeVal h)
    ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    univ_nonempty isClosed_univ convex_univ (fun _ => mem_univ _)
  exact ⟨g,fun t ht => hg ⟨t,ht⟩⟩

theorem extend_ball (h : IsCompact K) {f : T → E} (hf : ContinuousOn f K) (he : 0 < ε)
    (hs : MapsTo f K (ball a ε)) :
    ∃ g : C(T,E), EqOn g f K ∧ ∀ t, g t ∈ ball a ε := by
  rcases K.eq_empty_or_nonempty with hK|hK
  · subst K
    exact ⟨ContinuousMap.const _ a,eqOn_empty _ _,fun _ => mem_ball_self he⟩
  obtain ⟨s,hs',hh⟩ := h.exists_isMaxOn hK (show ContinuousOn (fun t => dist (f t) a) K from
    (continuous_id.dist continuous_const).comp_continuousOn hf)
  let r := dist (f s) a
  obtain ⟨g,hg,hg'⟩ := extend_closed (IsClosedEmbedding.subtypeVal h.isClosed)
    ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    (nonempty_closedBall.mpr (show 0 ≤ r from dist_nonneg)) isClosed_closedBall
    (convex_closedBall a r) (fun t => mem_closedBall.mpr (hh t.property))
  exact ⟨g,fun t ht => hg' ⟨t,ht⟩,fun t => closedBall_subset_ball (mem_ball.mp (hs hs')) (hg t)⟩

end


def CanMove (T : Type*) [TopologicalSpace T] {Y : Type*} [MetricSpace Y] (A : Set Y) :=
  ∀ (f : C(T,Y)) (ε : ℝ), 0 < ε → ∃ g : C(T,Y), ∀ t, g t ∈ A ∧ dist (g t) (f t) < ε

theorem CanMove.relative (h : CanMove T A) (ho : IsOpen A) (hk : IsCompact K)
    (f : C(T,E)) (hf : MapsTo f K A) (he : 0 < ε) :
    ∃ g : C(T,E), EqOn g f K ∧ ∀ t, g t ∈ A ∧ dist (g t) (f t) < ε := by
  obtain ⟨δ,hδ,hsub⟩ := (hk.image f.continuous).exists_thickening_subset_open ho
    (mapsTo_iff_image_subset.mp hf)
  have hp := half_pos hδ
  obtain ⟨c,hc,hc',hb⟩ := exists_continuous_zero_one_of_isClosed hk.isClosed
    (isOpen_thickening.preimage f.continuous).isClosed_compl
    (show Disjoint K (f ⁻¹' thickening (δ/2) (f '' K))ᶜ from disjoint_left.mpr
      fun t ht hn => hn (self_subset_thickening hp _ (mem_image_of_mem f ht)))
  obtain ⟨u,hu⟩ := h f (min ε (δ/2)) (lt_min he hp)
  let g : C(T,E) := ⟨fun t => f t + c t • (u t - f t),by fun_prop⟩
  have hg (t) : dist (g t) (f t) < min ε (δ/2) := by
    rw [dist_eq_norm]
    change ‖f t + c t • (u t - f t) - f t‖ < _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb t).2).trans_lt
      (by rw [← dist_eq_norm]; exact (hu t).2)
  refine ⟨g,fun t ht => by simp [g,show c t = 0 from hc ht],fun t =>
    ⟨?_,(lt_min_iff.mp (hg t)).1⟩⟩
  by_cases ht : t ∈ f ⁻¹' thickening (δ/2) (f '' K)
  · apply hsub
    rw [← add_halves δ]
    exact thickening_thickening_subset _ _ _ (mem_thickening_iff.mpr
      ⟨f t,ht,(lt_min_iff.mp (hg t)).2⟩)
  · simpa [g,show c t = 1 from hc' ht] using (hu t).1

theorem CanMove.relative_ball [CompleteSpace E] [ParacompactSpace T]
    (h : CanMove T A) (ho : IsOpen A) (hk : IsCompact K) [CompactSpace T]
    {f : T → E} (hf : ContinuousOn f K) (ha : MapsTo f K A)
    (he : 0 < ε) (hs : MapsTo f K (ball a ε)) :
    ∃ g : C(T,E), EqOn g f K ∧ ∀ t, g t ∈ ball a ε ∩ A := by
  obtain ⟨u,hu,hu'⟩ := extend_ball hk hf he hs
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range u.continuous).exists_thickening_subset_open
    isOpen_ball (range_subset_iff.mpr hu')
  obtain ⟨g,hg,hg'⟩ := h.relative ho hk u (fun t ht => hu.symm ht ▸ ha ht) hδ
  exact ⟨g,hg.trans hu,fun t => ⟨hsub (mem_thickening_iff.mpr
    ⟨u t,mem_range_self _,(hg' t).2⟩),(hg' t).1⟩⟩

end Selection
end Ensemble

