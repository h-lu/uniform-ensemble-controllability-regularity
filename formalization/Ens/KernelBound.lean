module

public import Ens.KernelDiff
public import Ens.Partial

/-! Uniform estimates for every ordered partial up to the kernel index. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff Real
variable {R : ℝ} {x y z : ℂ} {n b : ℕ}

variable {g : ℂ → ℂ} {j q : ℕ}

theorem smooth_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ k f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

theorem partial_last {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContDiff ℝ (j+1 : ℕ) f) (v : Directions (j+1)) :
    realPartial v f = realPartial (Fin.init v) (fun x => fderiv ℝ f x (axis (v (Fin.last j)))) := by
  funext x
  have hh : ContDiff ℝ j (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold realPartial
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_clm_apply_const_apply hh le_rfl]
  rfl

theorem partial_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : ℂ → E}
    (hf : ContDiff ℝ j f) (v : Directions j) (a : ℂ) (z : ℂ) :
    realPartial v (a • f) z = a • realPartial v f z := by
  unfold realPartial
  rw [iteratedFDeriv_const_smul_apply hf.contDiffAt]
  rfl

theorem partial_ct_step (n b : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (v : Directions (j+1)) (z : ℂ) :
    let w := axis (v (Fin.last j))
    realPartial v (cTransform (n+1) b g) z =
      ((n+b+1:ℕ):ℂ) * conj w * realPartial (Fin.init v) (cTransform n b g) z -
      ((b+1:ℕ):ℂ) * w * realPartial (Fin.init v) (cTransform n (b+1) g) z := by
  intro w
  let A := ((n+b+1:ℕ):ℂ) * conj w
  let B := ((b+1:ℕ):ℂ) * w
  have h1 := smooth_nat (cTransform_smooth n b hg hc) j
  have h2 := smooth_nat (cTransform_smooth n (b+1) hg hc) j
  rw [partial_last (smooth_nat (cTransform_smooth _ _ hg hc) _) v]
  have he : (fun x => fderiv ℝ (cTransform (n+1) b g) x w) =
      A • cTransform n b g - B • cTransform n (b+1) g :=
    funext fun x => cTransform_dir n b hg hc x w
  rw [he]
  unfold realPartial
  rw [iteratedFDeriv_sub_apply (f := A • cTransform n b g) (g := B • cTransform n (b+1) g) (h1.const_smul A).contDiffAt (h2.const_smul B).contDiffAt,
    iteratedFDeriv_const_smul_apply h1.contDiffAt,iteratedFDeriv_const_smul_apply h2.contDiffAt]
  rfl

theorem partial_ct_bound (n b : ℕ) (hj : j ≤ n) (v : Directions j) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ), ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      ∀ z ∈ closedBall (0:ℂ) R, ‖realPartial v (cTransform n b g) z‖ ≤
        C * (eLpNorm g 3).toReal := by
  induction j generalizing n b with
  | zero =>
    obtain ⟨C,hC,h⟩ := cTransform_bound n b R
    refine ⟨C,hC,fun g hg hs z hz => ?_⟩
    rw [partial_zero]
    exact h g (hg.continuous.memLp_of_hasCompactSupport
      ((isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hs)) hs z hz
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨C,hC,h⟩ := ih n b (by omega) (Fin.init v)
      obtain ⟨D,hD,k⟩ := ih n (b+1) (by omega) (Fin.init v)
      let w := axis (v (Fin.last j))
      let A := ((n+b+1:ℕ):ℂ) * conj w
      let B := ((b+1:ℕ):ℂ) * w
      refine ⟨‖A‖*C+‖B‖*D,by positivity,fun g hg hs z hz => ?_⟩
      have hc : HasCompactSupport g :=
        (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hs
      rw [partial_ct_step n b hg hc,add_mul,mul_assoc ‖A‖,mul_assoc ‖B‖]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h g hg hs z hz) (norm_nonneg _)))
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (k g hg hs z hz) (norm_nonneg _))))

