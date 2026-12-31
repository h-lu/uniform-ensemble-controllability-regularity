module

public import Ens.Data
public import Ens.Rectangle
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Ordered derivatives of dilates, convolutions and reflected test kernels. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
  {Q : Set ℂ} {j k q d m : ℕ} {p : ℝ≥0∞} {φ : ℂ → ℝ} {z x c : ℂ} {r t : ℝ}

theorem partial_inf (hf : ContDiff ℝ ∞ f) (v : Directions j) :
    ContDiff ℝ ∞ (realPartial v f) :=
  (jetAt (E := E) v).contDiff.comp (hf.iteratedFDeriv_right (i := j) (by simp))

theorem partial_comp_affine (hf : ContDiff ℝ ∞ f) (v : Directions j) (c : ℂ) (t : ℝ) :
    realPartial v (fun z => f (c + t • z)) =
      fun z => t^j • realPartial v f (c + t • z) := by
  induction j with
  | zero => ext1; simp only [partial_zero,pow_zero,one_smul]
  | succ j ih =>
    funext z
    have ha : ContDiff ℝ ∞ (fun z => f (c + t • z)) := by fun_prop
    rw [partial_first v (s := j+1) (ha.contDiffAt.of_le (by simp)) (by omega),ih,
      partial_first v (s := j+1) (hf.contDiffAt.of_le (by simp)) (by omega)]
    have hd := ((partial_inf hf (Fin.tail v)).differentiable (by simp) (c + t • z)).hasFDerivAt
    have hl : HasFDerivAt (fun z : ℂ => c + t • z)
        (t • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t).const_add c
    rw [show fderiv ℝ (fun y => t^j • realPartial (Fin.tail v) f (c + t • y)) z =
      _ from ((hd.comp z hl).const_smul (t^j)).fderiv]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_smul,pow_succ]

theorem partial_reflect (hf : ContDiff ℝ ∞ f) (v : Directions j) (x : ℂ) :
    realPartial v (fun y => f (x-y)) = fun y => (-1 : ℝ)^j • realPartial v f (x-y) := by
  simpa [sub_eq_add_neg] using partial_comp_affine hf v x (-1)

def smoothOut (f : ℂ → E) (φ : ℂ → ℝ) (x : ℂ) := ∫ y, φ (x-y) • f y

theorem smoothOut_smooth (hf : LocallyIntegrable f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ContDiff ℝ ∞ (smoothOut f φ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip hf hφ

theorem smoothOut_der (hf : LocallyIntegrable f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x v : ℂ) :
    fderiv ℝ (smoothOut f φ) x v = smoothOut f (fun y => fderiv ℝ φ y v) x := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip
  have hd := hc.hasFDerivAt_convolution_right L hf (hφ.of_le (by simp)) x
  have hi := (hc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) hf
    (hφ.continuous_fderiv (by simp)) x
  change fderiv ℝ (convolution f φ L volume) x v = _
  rw [hd.fderiv]
  unfold convolution
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem smoothOut_partial (hf : LocallyIntegrable f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Directions j) :
    realPartial v (smoothOut f φ) = smoothOut f (realPartial v φ) := by
  induction j with
  | zero =>
    rw [show realPartial v φ = φ by ext1; exact partial_zero _ _ _]
    exact funext fun _ => partial_zero _ _ _
  | succ j ih =>
    have ha := smoothOut_smooth hf hφ hc
    have hs : HasCompactSupport (realPartial (Fin.tail v) φ) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) j).comp_left (g := jetAt (E := ℝ) (Fin.tail v)) (map_zero _)
    funext x
    rw [partial_first v (s := j+1) (ha.contDiffAt.of_le (by simp)) (by omega),ih,
      smoothOut_der hf (partial_inf hφ _) hs]
    congr 2
    exact funext fun _ => (partial_first v (s := j+1) (hφ.contDiffAt.of_le (by simp)) (by omega)).symm


def avgK (Q : Set ℂ) (φ : ℂ → ℝ) (f : ℂ → E) (x : ℂ) :=
  ∫ y in interior Q, φ (x-y) • f y

theorem avgK_eq (Q : Set ℂ) (φ : ℂ → ℝ) (f : ℂ → E) :
    avgK Q φ f = smoothOut ((interior Q).indicator f) φ := by
  ext1 x
  unfold avgK smoothOut
  rw [← integral_indicator isOpen_interior.measurableSet]
  congr 1
  ext1 y
  by_cases hy : y ∈ interior Q <;> simp [hy]

theorem avgK_smooth (hf : IntegrableOn f (interior Q)) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ContDiff ℝ ∞ (avgK Q φ f) := by
  rw [avgK_eq]
  exact smoothOut_smooth ((integrable_indicator_iff isOpen_interior.measurableSet).2 hf).locallyIntegrable
    hφ hc

theorem avgK_weak {f : ℂ → Vec ℂ d} {J : Jets d q} (hQ : Rectangle Q)
    (hp : 1 ≤ p) (hf : SobolevData Q q p f J)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hx : ∀ y, x-y ∈ tsupport φ → y ∈ interior Q) (j : Fin (q+1)) (v : Directions j) :
    realPartial v (avgK Q φ f) x = avgK Q φ (J j v) x := by
  let _ : IsFiniteMeasure (volume.restrict (interior Q)) := isFiniteMeasure_restrict.mpr hQ.finite.ne
  have hi := (integrable_indicator_iff (μ := volume) (f := f)
    (isOpen_interior (s := Q)).measurableSet).2 (hf.1.integrable hp)
  let ψ : TestFunction ⟨interior Q,isOpen_interior⟩ ℝ ⊤ :=
    ⟨fun y => φ (x-y),by fun_prop,hc.comp_homeomorph (Homeomorph.subLeft x),
      fun y hy => hx y (tsupport_comp_subset_preimage φ (f := fun y => x-y) (by fun_prop) hy)⟩
  have he := (hf.2 j v).2.2 ψ
  change avgK Q φ (J j v) x = (-1:ℝ)^j.val •
    (∫ y in interior Q, realPartial v (fun y => φ (x-y)) y • f y) at he
  rw [partial_reflect hφ] at he
  simp only [smul_eq_mul,mul_smul,integral_smul] at he
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at he
  rw [avgK_eq,smoothOut_partial hi.locallyIntegrable hφ hc,← avgK_eq,he]
  rfl

end Ensemble

