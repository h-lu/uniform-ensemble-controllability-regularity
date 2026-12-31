module

public import Ens.Rows
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Local analytic roots on a fixed multiplicity stratum. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Polynomial Topology Filter
variable {n : ℕ}

theorem isolate_derivative {p : Polynomial ℂ} (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) :
    ∃ r : ℕ, (derivative^[r] p).eval z = 0 ∧ (derivative^[r+1] p).eval z ≠ 0 := by
  let m := p.rootMultiplicity z
  have hm : 0 < m := (rootMultiplicity_pos hp).mpr hz
  have h := fun j (hj : j < m) => isRoot_iterate_derivative_of_lt_rootMultiplicity hj
  refine ⟨m-1,h _ (by omega),fun he => ?_⟩
  apply lt_irrefl m
  apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mpr
  intro j hj
  rcases hj.eq_or_lt with rfl|hl
  · rwa [Nat.sub_add_cancel hm] at he
  · exact h j hl

def rootEqn (r : ℕ) (u : Mat ℂ n n × ℂ) : ℂ :=
  (derivative^[r] u.1.charpoly).eval u.2

theorem rootEqn_zero (u : Mat ℂ n n × ℂ) :
    rootEqn 0 u = (Matrix.scalar (Fin n) u.2 - u.1).det :=
  Matrix.eval_charpoly _ _

theorem rootEqn_deriv (r : ℕ) (M : Mat ℂ n n) (z : ℂ) :
    HasDerivAt (fun v => rootEqn r (M,v)) (rootEqn (r+1) (M,z)) z := by
  unfold rootEqn
  rw [Function.iterate_succ_apply']
  exact Polynomial.hasDerivAt (derivative^[r] M.charpoly) z

theorem rootEqn_fderiv {r : ℕ} {M : Mat ℂ n n} {z : ℂ}
    (hd : DifferentiableAt ℂ (rootEqn r) (M,z)) :
    fderiv ℂ (rootEqn r) (M,z) (0,1) = rootEqn (r+1) (M,z) := by
  have h : HasDerivAt (fun v => (M,v)) (0,1) z :=
    (hasDerivAt_const z M).prodMk (hasDerivAt_id' z)
  exact (hd.hasFDerivAt.comp_hasDerivAt z h).unique (rootEqn_deriv r M z)

theorem rootEqn_smooth (r : ℕ) : ContDiff ℂ ⊤ (rootEqn (n := n) r) := by
  induction r with
  | zero =>
    simp_rw [show rootEqn (n := n) 0 = _ from funext rootEqn_zero, Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro i _
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    apply ContDiff.sub
    · split
      · exact contDiff_snd
      · exact contDiff_const
    · exact (Matrix.entryLinearMap ℂ ℂ (σ i) i).toContinuousLinearMap.contDiff.comp contDiff_fst
  | succ r ih =>
    have he : rootEqn (n := n) (r+1) =
        fun u => fderiv ℂ (rootEqn r) u (0,1) :=
      funext fun u => (rootEqn_fderiv (ih.differentiable (by simp) u)).symm
    rw [he]
    exact (ih.fderiv_right le_top).clm_apply contDiff_const

theorem invertible_of_one {L : ℂ →L[ℂ] ℂ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := by
    intro a b hab
    apply mul_right_cancel₀ h
    change L a = L b at hab
    change a • L 1 = b • L 1
    rw [← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

/-- Analytic parameterization of a simple zero of an iterated derivative. -/
theorem root_chart (r : ℕ) (u : Mat ℂ n n × ℂ)
    (hu : rootEqn r u = 0) (hn : rootEqn (r+1) u ≠ 0) :
    ∃ g : Mat ℂ n n → ℂ, ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ⊤ g v.1 ∧ (rootEqn r v = 0 → g v.1 = v.2) := by
  have hc := (rootEqn_smooth r).contDiffAt (x := u)
  have hi : ((fderiv ℂ (rootEqn r) u).comp
      (ContinuousLinearMap.inr ℂ (Mat ℂ n n) ℂ)).IsInvertible := by
    apply invertible_of_one
    change fderiv ℂ (rootEqn r) u (0,1) ≠ 0
    exact (rootEqn_fderiv (hc.differentiableAt (by simp))).trans_ne hn
  have hp : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hp hi, ?_⟩
  have he := (hc.contDiffAt_implicitFunction hp hi).eventually (by simp)
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hp hi,
    (continuous_fst.tendsto u).eventually he] with v hv hg
  exact ⟨hg.restrict_scalars ℝ,fun h => hv.mp (h.trans hu.symm)⟩

end Ensemble

