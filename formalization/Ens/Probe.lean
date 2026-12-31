module

public import Ens.TestBound
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Detecting a nonzero coefficient of a tested differential expression. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {d m j s l : ℕ} {U V : Set ℂ} {z : ℂ}

open Complex Metric
open scoped ContDiff

def antiMonomial (a : ℂ) (j : ℕ) (z : ℂ) :=
  (j.factorial : ℂ)⁻¹ * (conjCLE z - conjCLE a)^j

theorem antiMonomial_smooth (a : ℂ) (j : ℕ) : ContDiff ℝ ∞ (antiMonomial a j) :=
  contDiff_const.mul ((conjCLE.contDiff.sub contDiff_const).pow j)

theorem antiMonomial_succ (a : ℂ) (j : ℕ) :
    db (antiMonomial a (j+1)) = antiMonomial a j := by
  funext z
  have hd := (conjCLE.differentiableAt (x := z)).sub_const (conjCLE a)
  have he : db (fun x => conjCLE x - conjCLE a) z = 1 := by
    rw [db_apply,fderiv_sub_const,conjCLE.fderiv]
    simp only [ContinuousLinearEquiv.coe_coe,conjCLE_apply,map_one,conj_I,mul_neg,I_mul_I]
    norm_num
  unfold antiMonomial
  have hd' : DifferentiableAt ℝ (fun x => (conjCLE x-conjCLE a)^(j+1)) z := hd.pow _
  rw [db_const_mul _ hd',db_apply,fderiv_fun_pow _ hd]
  simp only [smul_apply,nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
  rw [db_apply] at he
  have hpos : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn : ((j+1:ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp
  linear_combination (2 * (conjCLE z - conjCLE a)^j) * he

theorem dbJ_zero_fun (i : ℕ) : dbJ i (fun _ => 0) = fun _ => 0 := by
  induction i with
  | zero => rfl
  | succ i hi => rw [dbJ_succ,hi]; exact funext fun _ => db_holo (differentiableAt_const _)

theorem antiMonomial_jet (a : ℂ) (j k : ℕ) :
    dbJ k (antiMonomial a j) a = if k = j then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [antiMonomial]
    | succ j => simp [antiMonomial]
  | succ k ih =>
    cases j with
    | zero =>
      have he : db (antiMonomial a 0) = fun _ => 0 := by
        unfold antiMonomial
        simp only [pow_zero]
        exact funext fun _ => db_holo (differentiableAt_const _)
      rw [dbJ_succ',he,dbJ_zero_fun,ite_eq_right (Nat.succ_ne_zero _)]
    | succ j => simp only [dbJ_succ',antiMonomial_succ,ih,Nat.succ_inj]

def probe (a : ℂ) (t : StackIndex d j) (i : Fin d) :=
  if i = t.2 then antiMonomial a t.1.val else fun _ => 0

theorem probe_smooth (a : ℂ) (t : StackIndex d j) (i : Fin d) : ContDiff ℝ ∞ (probe a t i) := by
  unfold probe
  split
  · exact antiMonomial_smooth _ _
  · exact contDiff_const

theorem probe_jet (a : ℂ) (t b : StackIndex d j) :
    dbJ b.1.val (probe a t b.2) a = if b = t then 1 else 0 := by
  by_cases h : b.2 = t.2
  · rw [probe,ite_eq_left h,antiMonomial_jet]
    simp only [Prod.ext_iff,h,and_true,Fin.ext_iff]
  · have h' : b ≠ t := fun e => h (congrArg Prod.snd e)
    rw [probe,ite_eq_right h,ite_eq_right h']
    rw [dbJ_zero_fun]


theorem detect_value {a : ℂ} {u : ℂ → ℂ} (ho : IsOpen U) (ha : a ∈ U)
    (hu : ContinuousOn u U)
    (h : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ z, f z * u z) = 0) : u a = 0 := by
  have he : ∀ᵐ x ∂volume, x ∈ U → u x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.locallyIntegrableOn ho.measurableSet)
    intro g hg hgc hgu
    have hs : tsupport (Complex.ofRealCLM ∘ g) ⊆ tsupport g := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      exact subset_closure (show x ∈ Function.support g from
        fun h => hx (by rw [Function.comp_apply,h,map_zero]))
    simpa only [real_smul,Function.comp_apply,Complex.ofRealCLM_apply] using
      h _ (Complex.ofRealCLM.contDiff.comp hg)
        (IsCompact.of_isClosed_subset hgc (isClosed_tsupport _) hs) (hs.trans hgu)
  by_contra hn
  obtain ⟨V,hV,hVo,hVn,hne⟩ := open_ne_zero ho hu ha hn
  exact (hVo.measure_pos volume hVn).ne' (measure_mono_null
    (show V ⊆ {x | ¬ (x ∈ U → u x = 0)} from fun {x} hx h => hne x hx (h (hV hx))) (ae_iff.mp he))

def rowExpression (c : StackIndex d j → ℂ → ℂ) (H : Fin d → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ b, c b z * dbJ b.1.val (H b.2) z

theorem probe_expression (a : ℂ) (c : StackIndex d j → ℂ → ℂ) (t : StackIndex d j) :
    rowExpression c (probe a t) a = c t a := by
  simp only [rowExpression,probe_jet,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem expression_product {F : RowField d m} (ho : IsOpen U) (hf : SmoothRows s F U)
    (hj : j ≤ s) {c : StackIndex d j → ℂ → ℂ} (p : Fin m → Polynomial ℂ)
    (hz : z ∈ U) (hc : (∑ t, c t z • stackRows F j z t) = 0) :
    rowExpression c (rowProduct F (polyCol p)) z = 0 := by
  have hs := stack_product ho hf hj (polyCol_holo p).differentiableOn z hz
  simp only [rowExpression,hs,stack_apply,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul]
  have hh : (∑ t, c t z * dbJ t.1.val (F t.2 b) z) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,stackRows]
      using congrFun hc b
  rw [hh,zero_mul]

end Ensemble

