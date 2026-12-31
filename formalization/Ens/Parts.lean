module

public import Ens.Dbar
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Local integration by parts in the antiholomorphic direction. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Complex SeveralComplexVariables
variable {U : Set ℂ} {f g : ℂ → ℂ} {z : ℂ} {s j k : ℕ}

variable {T : Set ℂ}

theorem integrable_patch (hT : IsCompact T) (hTU : T ⊆ U) (hf : ContinuousOn f U)
    (hz : ∀ x ∉ T, f x = 0) : Integrable f :=
  ((hf.mono hTU).integrableOn_compact hT).integrable_of_forall_notMem_eq_zero hz

theorem tsupport_db : tsupport (db f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have hn := image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (fderiv ℝ f) from mt (fun h' => tsupport_fderiv_subset ℝ h') h)
  exact hx (by simp only [db,hn,dbarAlong_zero])

theorem tsupport_dbJ (j : ℕ) (f : ℂ → ℂ) : tsupport (dbJ j f) ⊆ tsupport f := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => rw [dbJ_succ]; exact tsupport_db.trans ih

theorem integral_db (ho : IsOpen U) (hf : ContDiff ℝ 1 f)
    (hg : ContDiffOn ℝ 1 g U) (hfc : HasCompactSupport f) (hfu : tsupport f ⊆ U) :
    (∫ x, f x * db g x) = - ∫ x, db f x * g x := by
  have hfd := (hf.fderiv_right (m := 0) (by simp)).continuous
  have hgd := (hg.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn
  have hi (v : ℂ) : Integrable (fun x => fderiv ℝ f x v * g x) := by
    refine integrable_patch hfc hfu
      ((hfd.clm_apply continuous_const).continuousOn.mul hg.continuousOn) fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (fderiv ℝ f) from mt (fun h' => tsupport_fderiv_subset ℝ h') hx)]
    simp
  have hi' (v : ℂ) : Integrable (fun x => f x * fderiv ℝ g x v) :=
    integrable_patch hfc hfu (hf.continuous.continuousOn.mul (hgd.clm_apply continuousOn_const))
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hi'' : Integrable (fun x => f x * g x) :=
    integrable_patch hfc hfu (hf.continuous.continuousOn.mul hg.continuousOn)
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have he (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi v) (hi' v) hi''
    (fun x _ => (hf.differentiable one_ne_zero x))
    (fun x hx => (hg.contDiffAt (ho.mem_nhds (hfu hx))).differentiableAt one_ne_zero)
  have h1 (x : ℂ) : f x * db g x =
      (2:ℂ)⁻¹ * (f x * fderiv ℝ g x 1 + I * (f x * fderiv ℝ g x I)) := by
    rw [db_apply]; ring
  have h2 (x : ℂ) : db f x * g x =
      (2:ℂ)⁻¹ * (fderiv ℝ f x 1 * g x + I * (fderiv ℝ f x I * g x)) := by
    rw [db_apply]; ring
  simp_rw [h1,h2]
  rw [integral_const_mul,integral_const_mul,integral_add (hi' 1) ((hi' I).const_mul I),
    integral_add (hi 1) ((hi I).const_mul I),integral_const_mul,integral_const_mul,
    he 1,he I]
  ring


theorem dbJ_global {n : ℕ} (hf : ContDiff ℝ s f) (hj : n + j ≤ s) :
    ContDiff ℝ n (dbJ j f) :=
  contDiffOn_univ.mp (dbJ_smooth isOpen_univ hf.contDiffOn hj)

theorem integral_dbJ (ho : IsOpen U) (hf : ContDiff ℝ j f)
    (hg : ContDiffOn ℝ j g U) (hfc : HasCompactSupport f) (hfu : tsupport f ⊆ U) :
    (∫ x, f x * dbJ j g x) = (-1:ℂ)^j * ∫ x, dbJ j f x * g x := by
  induction j generalizing f with
  | zero => rw [dbJ_zero,dbJ_zero,pow_zero,one_mul]
  | succ j ih =>
    have hfj : ContDiff ℝ j (db f) :=
      contDiffOn_univ.mp (db_smooth isOpen_univ hf.contDiffOn (by simp))
    have hfc' : HasCompactSupport (db f) := IsCompact.of_isClosed_subset hfc
      (isClosed_tsupport _) tsupport_db
    have he := ih hfj (hg.of_le (by exact_mod_cast Nat.le_succ j)) hfc'
      (tsupport_db.trans hfu)
    rw [dbJ_succ j g,dbJ_succ' j f,integral_db ho (hf.of_le (by
      exact_mod_cast Nat.succ_pos j)) (by
        simpa only [Nat.cast_one] using dbJ_smooth ho hg (k := 1) (j := j) (by omega))
      hfc hfu,he,pow_succ]
    ring

end Ensemble

