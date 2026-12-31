module

public import Ens.Stack

/-! A plateau in the stack ranks would reduce the coefficients to a holomorphic column of smaller size. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {d m j s l : ℕ} {U V : Set ℂ} {z : ℂ}

open SeveralComplexVariables

variable {F : RowField d m} {P : ℂ → Col m}

def dbCol (P : ℂ → Col m) (z : ℂ) : Col m := dbarAlong (fderiv ℝ P z) 1

theorem dbCol_apply (hp : DifferentiableAt ℝ P z) (i : Fin m) :
    dbCol P z i = db (fun w => P w i) z := by
  let T := (ContinuousLinearMap.proj i : Col m →L[ℂ] ℂ)
  have h : HasFDerivAt (fun w => P w i) ((T.restrictScalars ℝ).comp (fderiv ℝ P z)) z :=
    (T.restrictScalars ℝ).hasFDerivAt.comp _ hp.hasFDerivAt
  rw [db,h.fderiv,dbarAlong_comp_clm]
  rfl

theorem dbCol_holo (hp : DifferentiableAt ℝ P z) :
    dbCol P z = 0 ↔ DifferentiableAt ℂ P z := by
  rw [dbCol,dbarAlong_eq_zero_iff,differentiableAt_complex_iff_differentiableAt_real,
    and_iff_right hp,smul_eq_mul,mul_one]

theorem dbCol_comp_sub {B : Col l →L[ℂ] Col m} {Q : ℂ → Col l}
    (hp : DifferentiableAt ℂ P z) (hq : DifferentiableAt ℝ Q z) :
    dbCol (fun w => P w - B (Q w)) z = -B (dbCol Q z) := by
  have h : HasFDerivAt (fun w => B (Q w)) ((B.restrictScalars ℝ).comp (fderiv ℝ Q z)) z :=
    (B.restrictScalars ℝ).hasFDerivAt.comp _ hq.hasFDerivAt
  rw [dbCol,fderiv_fun_sub (hp.restrictScalars ℝ) h.differentiableAt,h.fderiv,dbarAlong_sub,
    dbarAlong_comp_clm,← dbCol,(dbCol_holo (hp.restrictScalars ℝ)).mpr hp,zero_sub]
  rfl

theorem dbCol_mem_ker (ho : IsOpen U) (hf : SmoothRows s F U) (hj : j < s)
    (hr : cRank (stack F j z) = cRank (stack F (j+1) z)) (hz : z ∈ U)
    (hp : DifferentiableAt ℝ P z) (he : ∀ w ∈ U, stack F j w (P w) = 0) :
    stack F j z (dbCol P z) = 0 := by
  have he' := stack_succ_ker hr (he z hz)
  funext t
  let i := t.2
  let k := t.1.val
  have hk : k ≤ j := Nat.le_of_lt_succ t.1.isLt
  let v := fun (b : Fin m) (w : ℂ) => dbJ k (F i b) w * P w b
  have h1 : EqOn (fun w => ∑ b, v b w) (fun _ => 0) U := fun w hw => by
    simpa only [stack_apply,Pi.zero_apply] using congrFun (he w hw) t
  have h2 (b) := dbJ_differentiable ho (hf i b) (lt_of_le_of_lt hk hj) hz
  have h3 (b) := differentiableAt_pi.mp hp b
  have h4 := db_congr ho h1 hz
  rw [db_holo (differentiableAt_const _),db_sum (v := v) (fun b _ => (h2 b).mul (h3 b))] at h4
  have h5 (b) : db (v b) z = dbJ (k+1) (F i b) z * P z b +
      dbJ k (F i b) z * dbCol P z b := by
    rw [dbJ_succ,dbCol_apply hp]
    exact db_mul (h2 b) (h3 b)
  simp_rw [h5, Finset.sum_add_distrib] at h4
  let t' : StackIndex d (j+1) := (⟨k+1,by omega⟩,i)
  have h6 : stack F (j+1) z (P z) t' + stack F j z (dbCol P z) t = 0 := by
    rw [stack_apply,stack_apply]
    exact h4
  simpa only [he',Pi.zero_apply,zero_add] using h6


theorem pivot_holo (ho : IsOpen U) (hf : SmoothRows s F U) (hj : j < s)
    (hr : ∀ z ∈ U, cRank (stack F j z) = cRank (stack F (j+1) z))
    (hl : ∀ z ∈ U, cRank (stack F j z) = l)
    {B : Col l →L[ℂ] Col m} {L : StackSpace d j →L[ℂ] Col l}
    (hi : ∀ z ∈ U, (pivotOp B L (stack F j z)).IsInvertible)
    (hp : DifferentiableOn ℂ P U) :
    DifferentiableOn ℂ (pivotCoeff B L (stack F j) P) U := by
  let Q := pivotCoeff B L (stack F j) P
  have he (w) (hw : w ∈ U) : stack F j w (P w - B (Q w)) = 0 := by
    rw [map_sub,show stack F j w (B (Q w)) = stack F j w (P w) from
      pivot_factor (hi _ hw) (hl w hw).le (P w),sub_self]
  intro z hz
  have hp' := (hp z hz).differentiableAt (ho.mem_nhds hz)
  have hW := (stack_smooth (l := 1) (j := j) ho hf (by omega)).contDiffAt (ho.mem_nhds hz)
  have hq : DifferentiableAt ℝ Q z := pivotCoeff_diff (hi z hz)
    (hW.differentiableAt (by simp)) (hp'.restrictScalars ℝ)
  have hc := ((B.restrictScalars ℝ).differentiableAt.comp z hq)
  have h := dbCol_mem_ker (P := fun w => P w - B (Q w)) ho hf hj (hr z hz) hz
    ((hp'.restrictScalars ℝ).sub hc) he
  rw [dbCol_comp_sub hp' hq,map_neg,neg_eq_zero] at h
  have hz' : dbCol Q z = 0 := by
    apply (hi z hz).injective
    rw [map_zero]
    exact (congrArg L h).trans (map_zero _)
  exact ((dbCol_holo hq).mp hz').differentiableWithinAt

/-- Smooth compact tests in local L¹. This is the common consequence of all
target norms needed for the full-column and equal-rank obstructions. -/
def LocalAreaDense (F : RowField d m) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ f : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) f → HasCompactSupport f →
    tsupport f ⊆ U → ∀ η : ℝ, 0 < η → ∃ p : Fin m → Polynomial ℂ,
      ∀ T ⊆ K, IsCompact T → ∀ i, areaNorm T (rowProduct F (polyCol p) i - f) ≤ η

theorem LocalAreaDense.mono (h : LocalAreaDense F U) (hs : V ⊆ U) : LocalAreaDense F V :=
  fun K hk hK f hf hfc hfu η hη => h K (hk.trans hs) hK f hf hfc (hfu.trans hs) η hη

theorem no_full_stack (hd : 0 < d) (ho : IsOpen U) (hu : U.Nonempty)
    (hf : SmoothRows s F U) (hj : j ≤ s) (h : LocalAreaDense F U)
    (hi : ∀ w ∈ U, m ≤ cRank (stack F j w)) : False := by
  apply not_dense_injective_stack hd ho hu (stack_continuous ho hf hj)
    (fun w hw => stack_injective (hi w hw))
  intro K hk hK f hfc hfs hfu η hη
  obtain ⟨p,hp⟩ := h K hk hK f hfc hfs hfu η hη
  have hh := (polyCol_holo p).differentiableOn (s := U)
  exact ⟨_,_,hh,fun i => (smooth_product ho hf hh i).of_le (by exact_mod_cast hj),
    stack_product ho hf hj hh,hp⟩

theorem no_rank_plateau (hd : 0 < d) (ho : IsOpen U) (hu : U.Nonempty)
    (hf : SmoothRows s F U) (hj : j < s) (h : LocalAreaDense F U)
    (hr : ∀ z ∈ U, cRank (stack F j z) = cRank (stack F (j+1) z)) : False := by
  have hc := stack_continuous ho hf hj.le
  obtain ⟨V,hV,hVo,hVn,l,hVl⟩ := rank_max_patch ho hu hc
  obtain ⟨x,hx⟩ := hVn
  obtain ⟨T,hT,hTo,hTx,B,L,hT'⟩ := pivot_patch hVo hx (hc.mono hV) (hVl _ hx)
  have hTU := hT.trans hV
  let W (z : ℂ) := (stack F j z).comp B
  have hW : ContinuousOn W T := by
    let R : (Col m →L[ℂ] StackSpace d j) →L[ℂ] Col l →L[ℂ] StackSpace d j :=
      (ContinuousLinearMap.apply ℂ _ B).comp
      (ContinuousLinearMap.compL ℂ _ _ _)
    exact R.continuous.comp_continuousOn (hc.mono hTU)
  have hWi (z) (hz : z ∈ T) : Function.Injective (W z) :=
    fun _ _ e => (hT' z hz).injective (congrArg L e)
  apply not_dense_injective_stack hd hTo ⟨x,hTx⟩ hW hWi
  intro K hk hK f hfc hfs hfu η hη
  obtain ⟨p,hp⟩ := (h.mono hTU) K hk hK f hfc hfs hfu η hη
  have hf' : SmoothRows s F T := fun i b => (hf i b).mono hTU
  have hl' (z) (hz : z ∈ T) := hVl z (hT hz)
  have hh := (polyCol_holo p).differentiableOn (s := T)
  refine ⟨_,rowProduct F (polyCol p),
    pivot_holo hTo hf' hj (fun z hz => hr z (hTU hz)) hl' hT' hh,
    fun i => (smooth_product hTo hf' hh i).of_le (by exact_mod_cast hj.le),?_,hp⟩
  intro z hz t
  exact (stack_product hTo hf' hj.le hh z hz t).trans (congrFun
    (pivot_factor (hT' z hz) (hl' z hz).le (polyCol p z)).symm t)

end Ensemble

