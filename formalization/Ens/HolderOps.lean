module

public import Ens.LocalHolder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Algebra and change of variables for the neighborhood regularity class. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ} {s t : ℕ} {f g : E → F} {v : E → G} {x : E}

namespace HClass

theorem bilinear (B : F →L[ℝ] G →L[ℝ] H) (hf : HClass s α f)
    (hv : HClass s α v) : HClass s α (fun x => B (f x) (v x)) := by
  induction s generalizing F G H with
  | zero =>
    refine hClass_zero hf.exp ((B.continuous.comp hf.smooth.continuous).clm_apply
      hv.smooth.continuous) (fun ha => ?_)
    exact LocalPower.bilinear B (hf.localPower ha) (hv.localPower ha)
      hf.smooth.continuous hv.smooth.continuous
  | succ s ih =>
    refine of_der ((B.contDiff.comp hf.smooth).clm_apply hv.smooth) ?_
    have hf' := hf.smooth.differentiable (by simp)
    have hv' := hv.smooth.differentiable (by simp)
    rw [funext (f := fderiv ℝ (fun x => B (f x) (v x))) (fun x =>
      B.fderiv_of_bilinear (hf' x) (hv' x))]
    exact (ih (B.precompR E) (hf.mono s.le_succ) hv.der).add
      (ih (B.precompL E) hf.der (hv.mono s.le_succ))

theorem comp_outer {g : F → G} (hf : HClass s α f)
    (hg : ∀ x, ContDiffAt ℝ (↑s+1) g (f x)) : HClass s α (g ∘ f) := by
  induction s generalizing G with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at hg
    refine hClass_zero hf.exp (continuous_iff_continuousAt.mpr fun x =>
      (hg x).continuousAt.comp hf.smooth.continuous.continuousAt) (fun ha =>
        (hf.localPower ha).comp_outer hf.smooth.continuous hg)
  | succ s ih =>
    have hg' (x : E) := (hg x).of_le (show ((s+1 : ℕ) : WithTop ℕ∞) ≤ ↑(s+1 : ℕ)+1 by
      exact le_self_add)
    refine of_der (contDiff_iff_contDiffAt.mpr fun x =>
      (hg' x).comp x hf.smooth.contDiffAt) ?_
    rw [funext (f := fderiv ℝ (g ∘ f)) (fun x => fderiv_comp x
      ((hg' x).differentiableAt (by simp)) (hf.smooth.differentiable (by simp) x))]
    exact bilinear (ContinuousLinearMap.compL ℝ E F G)
      (ih (hf.mono s.le_succ) (g := fderiv ℝ g)
        (fun x => (hg x).fderiv_right (by simp))) hf.der

theorem comp_inner {g : F → G} (hg : HClass s α g) (hf : ContDiff ℝ (↑s+1) f) :
    HClass s α (g ∘ f) := by
  induction s generalizing G with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at hf
    exact hClass_zero hg.exp (hg.smooth.continuous.comp hf.continuous) (fun ha =>
      (hg.localPower ha).comp_inner ha.le hf)
  | succ s ih =>
    have hf' := hf.of_le (show ((s+1 : ℕ) : WithTop ℕ∞) ≤ ↑(s+1 : ℕ)+1 by exact le_self_add)
    refine of_der (hg.smooth.comp hf') ?_
    rw [funext (f := fderiv ℝ (g ∘ f)) (fun x => fderiv_comp x
      (hg.smooth.differentiable (by simp) (f x)) (hf'.differentiable (by simp) x))]
    exact bilinear (ContinuousLinearMap.compL ℝ E F G)
      (ih hg.der (by simpa using hf')) (of_succ hg.exp (hf.fderiv_right le_rfl))

theorem mul {f g : E → ℝ} (hf : HClass s α f) (hg : HClass s α g) :
    HClass s α (fun x => f x * g x) := bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem finite_sum {ι : Type} (ha : α ∈ Icc (0 : ℝ) 1) (I : Finset ι) {a : ι → E → F}
    (h : ∀ i, HClass s α (a i)) : HClass s α (fun x => ∑ i ∈ I, a i x) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact of_succ ha contDiff_const
  | @insert i I hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end HClass


theorem hClass_matrix {n m : ℕ} {K : Type} [RCLike K] {A : E → Mat K n m}
    (ha : α ∈ Icc (0 : ℝ) 1) (h : ∀ i j, HClass s α (fun x => A x i j)) :
    HClass s α A := by
  rw [show A = fun x => ∑ i, ∑ j, Matrix.single i j (A x i j) from
    funext fun x => Matrix.matrix_eq_sum_single (A x)]
  refine HClass.finite_sum ha _ fun i => HClass.finite_sum ha _ fun j => ?_
  exact (h i j).comp_outer (g := (Matrix.singleLinearMap ℝ (α := K) i j).toContinuousLinearMap)
    (fun _ => ContinuousLinearMap.contDiff _ |>.contDiffAt)

theorem hClass_scalar {a : ℝ → F} (ha : α ∈ Icc (0 : ℝ) 1) (hs : ContDiff ℝ s a)
    (h : 0 < α → LocalPower α (iteratedDeriv s a)) : HClass s α a := by
  refine ⟨ha,hs,fun hp => (h hp).rewrite fun x y => ?_⟩
  simp only [iteratedDeriv_eq_equiv_comp,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]

theorem HClass.scalar {a : ℝ → F} (h : HClass s α a) (hp : 0 < α) :
    LocalPower α (iteratedDeriv s a) := by
  refine (h.holder hp).rewrite fun x y => ?_
  simp only [iteratedDeriv_eq_equiv_comp,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]

end Ensemble

