module

public import Ens.Parts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Dilation of compactly supported tests in the plane. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Complex SeveralComplexVariables
variable {U : Set ℂ} {f g : ℂ → ℂ} {z : ℂ} {s j k : ℕ}

open Metric

def planarAffine (a : ℂ) (r : ℝ) (z : ℂ) := r • (z - a)

theorem planarAffine_diff (a : ℂ) (r : ℝ) (z : ℂ) :
    HasFDerivAt (planarAffine a r) (r • ContinuousLinearMap.id ℝ ℂ) z :=
  ((hasFDerivAt_id z).sub_const a).const_smul r

theorem db_planarAffine (a : ℂ) (r : ℝ) (hf : DifferentiableAt ℝ f (planarAffine a r z)) :
    db (f ∘ planarAffine a r) z = r * db f (planarAffine a r z) := by
  rw [db_apply,db_apply,(hf.hasFDerivAt.comp z (planarAffine_diff a r z)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul]
  simp only [real_smul]
  ring

theorem dbJ_planarAffine (a : ℂ) (r : ℝ) (hf : ContDiff ℝ j f) :
    dbJ j (f ∘ planarAffine a r) =
      fun x => (r : ℂ)^j * dbJ j f (planarAffine a r x) := by
  induction j with
  | zero => ext; simp
  | succ j ih =>
    rw [dbJ_succ,dbJ_succ,ih (hf.of_le (by exact_mod_cast Nat.le_succ j))]
    funext x
    have hd := (dbJ_global (n := 1) (j := j) hf (by omega)).differentiable (by simp)
    change db (fun y => (r : ℂ)^j * (dbJ j f ∘ planarAffine a r) y) x = _
    rw [db_const_mul _ ((hd _).comp x (planarAffine_diff a r x).differentiableAt)]
    rw [db_planarAffine _ _ (hd _),pow_succ,mul_assoc]

theorem integral_planarAffine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂ) {r : ℝ} (hr : 0 < r) (φ : ℂ → E) :
    (∫ z, φ (planarAffine a r⁻¹ z)) = r ^ 2 • (∫ z, φ z) := by
  rw [show (fun z => φ (planarAffine a r⁻¹ z)) = (fun z => φ (r⁻¹ • (z - a))) from rfl,
    integral_sub_right_eq_self (fun z : ℂ => φ (r⁻¹ • z)) a,
    Measure.integral_comp_smul_of_nonneg volume φ r⁻¹ (hR := by positivity),
    Complex.finrank_real_complex, inv_pow,inv_inv]


theorem scaled_test (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ) (r : ℝ), 0 < r →
      ∃ φ : ℂ → ℂ, ContDiff ℝ k φ ∧ tsupport φ ⊆ closedBall a (r*δ) ∧
        (∫ z, φ z) = (r:ℂ)^2 ∧ (∫ z, ‖φ z‖) = r^2 ∧
        ∀ z ∈ closedBall a (r*δ), ‖dbJ k φ z‖ ≤ r⁻¹ ^ k * C := by
  let b : ContDiffBump (0:ℂ) := ⟨δ/2,δ,by positivity,by linarith⟩
  let f := fun z => (b.normed volume z : ℂ)
  have hf : ContDiff ℝ k f := Complex.ofRealCLM.contDiff.comp
    (b.contDiff_normed (n := k))
  have hn (z) : ‖f z‖ = b.normed volume z := by
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed z)]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) δ).exists_bound_of_continuousOn
    ((dbJ_global (j := k) (n := 0) hf (by omega)).continuous.continuousOn)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun a r hr => ?_⟩
  let T := planarAffine a r⁻¹
  have hT (z) : T z ∈ closedBall (0:ℂ) δ ↔ z ∈ closedBall a (r*δ) := by
    rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_eq_norm]
    simp only [T,planarAffine,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
  refine ⟨f ∘ T,hf.comp (by unfold T planarAffine; fun_prop),?_,?_,?_,?_⟩
  · refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    apply (hT z).mp
    change T z ∈ closedBall (0:ℂ) b.rOut
    rw [← b.tsupport_normed_eq (μ := volume)]
    refine subset_closure ?_
    intro h
    exact hz (by simp only [Function.comp_apply,f,h,Complex.ofReal_zero])
  · have he : (∫ z, f z) = 1 := by
      unfold f
      rw [integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
    change (∫ z, f (planarAffine a r⁻¹ z)) = _
    rw [integral_planarAffine a hr f,he,real_smul,Complex.ofReal_pow,mul_one]
  · simp only [Function.comp_apply,hn,T]
    rw [integral_planarAffine a hr (b.normed volume),b.integral_normed,smul_eq_mul,mul_one]
  · intro z hz
    unfold T
    rw [dbJ_planarAffine _ _ hf,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left ((hC _ ((hT z).mpr hz)).trans (le_max_left _ _))
      (by positivity)


def areaNorm (T : Set ℂ) (g : ℂ → ℂ) : ℝ := ∫ z in T, ‖g z‖

theorem areaNorm_nonneg (T : Set ℂ) (g : ℂ → ℂ) : 0 ≤ areaNorm T g :=
  integral_nonneg fun _ => norm_nonneg _

/-- Testing on a disk of radius proportional to r. The constant is uniform in
both its center and its scale. Only continuity is used at the top order. -/
theorem dbJ_disk_estimate (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U T : Set ℂ} {g : ℂ → ℂ} {a v : ℂ} {r M : ℝ},
      IsOpen U → IsCompact T → T ⊆ U → ContDiffOn ℝ k g U → 0 < r →
      closedBall a (r * δ) ⊆ T →
      (∀ z ∈ closedBall a (r * δ), ‖dbJ k g z - v‖ ≤ M) →
      r ^ (k + 2) * (‖v‖ - M) ≤ C * areaNorm T g := by
  obtain ⟨C,hC,hφ⟩ := scaled_test k hδ
  refine ⟨C,hC,?_⟩
  intro U T g a v r M ho hT hTU hg hr hsub hm
  obtain ⟨φ,hf,hfs,hfe,hfn,hfd⟩ := hφ a r hr
  have hfc : HasCompactSupport φ := IsCompact.of_isClosed_subset (isCompact_closedBall a _)
    (isClosed_tsupport _) hfs
  have hfi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfc
  have hfu := hfs.trans (hsub.trans hTU)
  have hc : ContinuousOn (dbJ k g) U :=
    (dbJ_smooth (j := k) (k := 0) ho hg (by simp)).continuousOn
  have hi : Integrable (fun z => φ z * dbJ k g z) :=
    integrable_patch hfc hfu (hf.continuous.continuousOn.mul hc)
      fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have h1 : ‖(∫ z, φ z * dbJ k g z) - (r:ℂ)^2 * v‖ ≤ r^2 * M := by
    rw [← hfe, ← integral_mul_const, ← integral_sub hi (hfi.mul_const v),← hfn,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hfi.norm.mul_const M) (Filter.Eventually.of_forall fun z => ?_)
    change ‖φ z * dbJ k g z - φ z * v‖ ≤ ‖φ z‖ * M
    by_cases hz : z ∈ tsupport φ
    · rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (hm z (hfs hz)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  have h2 : ‖∫ z, φ z * dbJ k g z‖ ≤ r⁻¹ ^ k * C * areaNorm T g := by
    rw [integral_dbJ ho hf hg hfc hfu,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    have hfi' := (tsupport_dbJ k φ).trans hfs
    have hu : ∀ z ∉ T, dbJ k φ z * g z = 0 := by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (mt (fun h => hsub (hfi' h)) hz),zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu, areaNorm,← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hg.continuousOn.mono hTU).integrableOn_compact hT).norm.const_mul _)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hz : z ∈ tsupport (dbJ k φ)
    · exact hfd z (hfi' hz)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      positivity
  have h3 := norm_le_norm_add_norm_sub (∫ z, φ z * dbJ k g z) ((r:ℂ)^2*v)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h3
  have h4 : r ^ 2 * (‖v‖ - M) ≤ r⁻¹ ^ k * C * areaNorm T g := by linarith
  rw [inv_pow,mul_assoc,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h4
  rw [pow_add]
  convert h4 using 1
  ring

end Ensemble

