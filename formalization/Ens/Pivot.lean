module

public import Ens.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Fixed linear complements over an open patch of constant rank. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {l m : ℕ}

abbrev Col (m : ℕ) := Fin m → ℂ

def cRank (A : E →L[ℂ] F) := finrank ℂ (LinearMap.range A.toLinearMap)

@[simp] theorem finrank_col (l : ℕ) : finrank ℂ (Col l) = l := by
  exact (finrank_fintype_fun_eq_card ℂ (η := Fin l)).trans (Fintype.card_fin l)

omit [FiniteDimensional ℂ F] in
theorem cRank_le (A : E →L[ℂ] F) : cRank A ≤ finrank ℂ E :=
  LinearMap.finrank_range_le _

theorem pivot_maps (A : E →L[ℂ] F) (h : cRank A = l) :
    ∃ (B : Col l →L[ℂ] E) (L : F →L[ℂ] Col l),
      L.comp (A.comp B) = ContinuousLinearMap.id ℂ _ := by
  let f := A.toLinearMap
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Col l) (LinearMap.range f)
    ((finrank_col l).trans h.symm)
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let B := (g.comp e.toLinearMap).toContinuousLinearMap
  have hi : Function.Injective (A.comp B) := by
    have he (v : Col l) : (A.comp B) v = (e v).val :=
      congrArg Subtype.val (DFunLike.congr_fun hg (e v))
    intro x y hxy
    rw [he,he] at hxy
    exact e.injective (Subtype.ext hxy)
  obtain ⟨L,hL⟩ := (A.comp B).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨B,L.toContinuousLinearMap,ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem pivot_range {A : E →L[ℂ] F} {B : Col l →L[ℂ] E} (hi : Function.Injective (A.comp B)) :
    finrank ℂ (LinearMap.range (A.comp B).toLinearMap) = l :=
  (LinearMap.finrank_range_of_inj (f := (A.comp B).toLinearMap) hi).trans (finrank_col l)

omit [FiniteDimensional ℂ F] in
theorem pivot_le {A : E →L[ℂ] F} {B : Col l →L[ℂ] E} (hi : Function.Injective (A.comp B)) :
    l ≤ cRank A := by
  rw [← pivot_range hi]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap)

omit [FiniteDimensional ℂ F] in
theorem pivot_factor {A : E →L[ℂ] F} {B : Col l →L[ℂ] E} {L : F →L[ℂ] Col l}
    (hi : (L.comp (A.comp B)).IsInvertible) (hr : cRank A ≤ l) (v : E) :
    A (B ((L.comp (A.comp B)).inverse (L (A v)))) = A v := by
  have hinj : Function.Injective (A.comp B) :=
    fun _ _ h => hi.injective (congrArg L h)
  have he : LinearMap.range (A.comp B).toLinearMap = LinearMap.range A.toLinearMap :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap)
      (hr.trans_eq (pivot_range hinj).symm)
  obtain ⟨w,hw⟩ := (show A v ∈ LinearMap.range (A.comp B).toLinearMap from he.symm ▸
    (show A v ∈ LinearMap.range A.toLinearMap from ⟨v,rfl⟩))
  rw [(hi.inverse_apply_eq).mpr (show L (A v) = _ from congrArg L hw.symm)]
  exact hw


variable {V : Set ℂ} {W : ℂ → E →L[ℂ] F}

def pivotOp (B : Col l →L[ℂ] E) (L : F →L[ℂ] Col l) :
    (E →L[ℂ] F) →L[ℂ] Col l →L[ℂ] Col l :=
  (ContinuousLinearMap.compL ℂ _ _ _ L).comp
    (ContinuousLinearMap.apply ℂ _ B |>.comp (ContinuousLinearMap.compL ℂ _ _ _))

theorem pivot_patch {z : ℂ} (ho : IsOpen V) (hz : z ∈ V)
    (hw : ContinuousOn W V) (hr : cRank (W z) = l) :
    ∃ U ⊆ V, IsOpen U ∧ z ∈ U ∧ ∃ (B : Col l →L[ℂ] E) (L : F →L[ℂ] Col l),
       ∀ w ∈ U, (pivotOp B L (W w)).IsInvertible := by
  obtain ⟨B,L,h⟩ := pivot_maps (W z) hr
  have he : (pivotOp B L (W z)).IsInvertible := by
    change (L.comp ((W z).comp B)).IsInvertible
    rw [h]
    exact ⟨ContinuousLinearEquiv.refl _ _,rfl⟩
  have hp := (pivotOp B L).continuous.continuousAt.comp (hw.continuousAt (ho.mem_nhds hz))
  have hm := hp.preimage_mem_nhds
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds he)
  obtain ⟨U,hU,hUo,hzU⟩ := mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds hz) hm)
  exact ⟨U,hU.trans inter_subset_left,hUo,hzU,B,L,fun w hw' => (hU hw').2⟩

theorem rank_lower_patch {z : ℂ} (ho : IsOpen V) (hz : z ∈ V) (hw : ContinuousOn W V) :
    ∃ U ⊆ V, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, cRank (W z) ≤ cRank (W w) := by
  obtain ⟨U,hU,hUo,hzU,B,L,hh⟩ := pivot_patch ho hz hw rfl
  exact ⟨U,hU,hUo,hzU,fun w hw' => pivot_le (B := B)
    (fun _ _ h => (hh w hw').injective (congrArg L h))⟩

theorem rank_max_patch (ho : IsOpen V) (hv : V.Nonempty) (hw : ContinuousOn W V) :
    ∃ U ⊆ V, IsOpen U ∧ U.Nonempty ∧ ∃ l, ∀ w ∈ U, cRank (W w) = l := by
  have hb : BddAbove ((fun z => cRank (W z)) '' V) :=
    ⟨finrank ℂ E,by rintro _ ⟨z,_,rfl⟩; exact cRank_le _⟩
  obtain ⟨z,hz,hm⟩ := Nat.sSup_mem (hv.image _) hb
  obtain ⟨U,hU,hUo,hzU,hh⟩ := rank_lower_patch ho hz hw
  refine ⟨U,hU,hUo,⟨z,hzU⟩,cRank (W z),fun w hw' => le_antisymm ?_ (hh w hw')⟩
  exact (le_csSup hb ⟨w,hU hw',rfl⟩).trans_eq hm.symm


variable [NormedSpace ℝ E] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] {P : ℂ → E} {a : ℂ}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem real_clm_apply (hw : DifferentiableAt ℝ W a) (hp : DifferentiableAt ℝ P a) :
    DifferentiableAt ℝ (fun z => W z (P z)) a :=
  (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).differentiableAt).comp a hw).clm_apply hp

def pivotCoeff (B : Col l →L[ℂ] E) (L : F →L[ℂ] Col l) (W : ℂ → E →L[ℂ] F)
    (P : ℂ → E) (z : ℂ) : Col l := (pivotOp B L (W z)).inverse (L (W z (P z)))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem pivotCoeff_diff {B : Col l →L[ℂ] E} {L : F →L[ℂ] Col l}
    (hi : (pivotOp B L (W a)).IsInvertible) (hw : DifferentiableAt ℝ W a)
    (hp : DifferentiableAt ℝ P a) : DifferentiableAt ℝ (pivotCoeff B L W P) a := by
  have h₁ := ((pivotOp B L).differentiableAt.restrictScalars ℝ).comp a hw
  have h₂ := ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).restrictScalars ℝ
  have h₃ := (L.differentiableAt.restrictScalars ℝ).comp a (real_clm_apply hw hp)
  have h₄ : DifferentiableAt ℝ (ContinuousLinearMap.inverse ∘ ⇑(pivotOp B L) ∘ W) a :=
    h₂.comp a h₁
  exact real_clm_apply h₄ h₃

end Ensemble

