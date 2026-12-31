module

public import Ens.Partial
public import TestCalculus.Commutation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The ordered real partials and weak testing on open subsets of the plane. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open TopologicalSpace
open scoped ContDiff LineDeriv Distributions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens ℂ}
  {f : ℂ → E} {U : Set ℂ} {s j k : ℕ} {z : ℂ}


theorem partial_first (v : Directions (j+1)) (hf : ContDiffAt ℝ s f z) (hj : j < s) :
    realPartial v f z = fderiv ℝ (realPartial (Fin.tail v) f) z (axis (v 0)) := by
  have h := partial_succ hf hj (v 0) (Fin.tail v)
  rwa [Fin.cons_self_tail] at h

theorem partial_smooth (v : Directions j) (hf : ContDiffAt ℝ s f z) (hj : k + j ≤ s) :
    ContDiffAt ℝ k (realPartial v f) z :=
  (jetAt (E := E) v).contDiff.contDiffAt.comp z
    (hf.iteratedFDeriv_right (m := k) (i := j) (by exact_mod_cast hj))

theorem partial_continuous (v : Directions j) (hf : ContDiffAt ℝ s f z) (hj : j ≤ s) :
    ContinuousAt (realPartial v f) z :=
  (partial_smooth (k := 0) v hf (by omega)).continuousAt

theorem test_partial (φ : 𝓓(Ω, ℝ)) (v : Directions j) :
    realPartial v φ = (∂^{axis ∘ v} φ : 𝓓(Ω, ℝ)) := by
  induction j with
  | zero => exact funext fun _ => partial_zero _ _ _
  | succ j ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    funext z
    have hf : ContDiffAt ℝ (↑(j+1) : WithTop ℕ∞) φ z := φ.contDiff.contDiffAt.of_le (by simp)
    rw [partial_first v hf (Nat.lt_succ_self j),ih,Rd.lineDerivOp_testFunction_apply]
    rfl

theorem test_partial_first (φ : 𝓓(Ω, ℝ)) (v : Directions (j+1)) :
    realPartial v φ = realPartial (Fin.tail v) (∂_{axis (v 0)} φ : 𝓓(Ω, ℝ)) := by
  rw [test_partial,test_partial,LineDeriv.iteratedLineDerivOp_succ_left,
    TestFunction.lineDerivOp_iteratedLineDerivOp_comm]
  rfl

theorem test_mul_integrable (φ : 𝓓(Ω, ℝ)) (hf : ContinuousOn f Ω) :
    Integrable (fun x => φ x • f x) := by
  refine ((φ.contDiff.continuous.continuousOn.smul (hf.mono φ.tsupport_subset)).integrableOn_compact (μ := volume) φ.hasCompactSupport).integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  change φ x • f x = 0
  rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]

theorem integral_test_first (φ : 𝓓(Ω, ℝ)) (hf : ContDiffOn ℝ 1 f Ω) (w : ℂ) :
    (∫ z, φ z • fderiv ℝ f z w) = -∫ z, (∂_{w} φ) z • f z := by
  have hv : ContinuousOn (fun z => fderiv ℝ f z w) Ω :=
    (hf.fderiv_of_isOpen Ω.isOpen (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const
  have he : ∀ x, (∂_{w} φ) x = fderiv ℝ φ x w := Rd.lineDerivOp_testFunction_apply _ _
  have hi := test_mul_integrable (∂_{w} φ) hf.continuousOn
  simp_rw [he] at hi ⊢
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi
    (test_mul_integrable φ hv) (test_mul_integrable φ hf.continuousOn)
    (fun x _ => φ.contDiff.differentiable (by simp) x)
    (fun x hx => (hf.contDiffAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).differentiableAt one_ne_zero)


theorem integral_test_partial (φ : 𝓓(Ω, ℝ)) (hf : ContDiffOn ℝ s f Ω)
    (v : Directions j) (hj : j ≤ s) :
    (∫ z, φ z • realPartial v f z) = (-1:ℝ)^j • (∫ z, realPartial v φ z • f z) := by
  induction j generalizing φ with
  | zero =>
    simp only [partial_zero,pow_zero,one_smul]
  | succ j ih =>
    have hd : ContDiffOn ℝ 1 (realPartial (Fin.tail v) f) Ω := by
      intro x hx
      simpa only [Nat.cast_one] using
        (partial_smooth (k := 1) (Fin.tail v) (hf.contDiffAt (Ω.isOpen.mem_nhds hx))
          (by omega)).contDiffWithinAt (s := (Ω : Set ℂ))
    have he (z : ℂ) : φ z • realPartial v f z =
        φ z • fderiv ℝ (realPartial (Fin.tail v) f) z (axis (v 0)) := by
      by_cases h : z ∈ tsupport φ
      · rw [partial_first v (hf.contDiffAt (Ω.isOpen.mem_nhds (φ.tsupport_subset h))) hj]
      · rw [image_eq_zero_of_notMem_tsupport h,zero_smul,zero_smul]
    simp_rw [he]
    rw [integral_test_first φ hd,ih _ _ (by omega),test_partial_first,pow_succ,mul_neg_one,neg_smul]

theorem integral_test_restrict (φ : 𝓓(Ω, ℝ)) (g : ℂ → E) :
    (∫ z in (Ω : Set ℂ), φ z • g z) = ∫ z, φ z • g z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport (mt (fun h => φ.tsupport_subset h) hz),zero_smul]

theorem weak_test_partial (φ : 𝓓(Ω, ℝ)) (hf : ContDiffOn ℝ s f Ω)
    (v : Directions j) (hj : j ≤ s) :
    (∫ z in (Ω : Set ℂ), φ z • realPartial v f z) =
      (-1:ℝ)^j • (∫ z in (Ω : Set ℂ), realPartial v φ z • f z) := by
  rw [integral_test_restrict,integral_test_partial φ hf v hj,test_partial,integral_test_restrict]

end Ensemble

