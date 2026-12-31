/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
/- Modified for the ensemble formalization. This excerpt retains only the test-function commutation argument from SchwartzCutoff.lean and its direct Mathlib imports. See provenance.json. -/
module


public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.TemperedDistribution

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped SchwartzMap LineDeriv Distributions

/-! ### Commuting directional derivatives -/

namespace LineDeriv

variable {V E : Type*} [LineDeriv V E E]

/-- If directional derivatives commute pairwise, `∂_a ∂_b x = ∂_b ∂_a x`, then a directional
derivative commutes with every iterated one: `∂_a ∂^v x = ∂^v ∂_a x`. -/
theorem lineDerivOp_iteratedLineDerivOp_comm_of
    (h : ∀ (a b : V) (x : E), ∂_{a} (∂_{b} x) = ∂_{b} (∂_{a} x)) {k : ℕ} (a : V)
    (v : Fin k → V) (x : E) : ∂_{a} (∂^{v} x) = ∂^{v} (∂_{a} x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, h, ih]

end LineDeriv

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Directional derivatives of a Schwartz function commute: `∂_a ∂_b u = ∂_b ∂_a u`. This is the
symmetry of the second derivative of a `C^2` function (Mathlib's
`ContDiffAt.isSymmSndFDerivAt`), read through `∂^{(a, b)} u(x) = D^2 u(x)(a, b)`
(`SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv`). -/
theorem lineDerivOp_comm (u : 𝓢(E, F)) (a b : E) : ∂_{a} (∂_{b} u) = ∂_{b} (∂_{a} u) := by
  ext x
  have h1 : ∂_{a} (∂_{b} u) x = ∂^{![a, b]} u x := rfl
  have h2 : ∂_{b} (∂_{a} u) x = ∂^{![b, a]} u x := rfl
  rw [h1, h2, iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_eq_iteratedFDeriv]
  exact IsSymmSndFDerivAt.iteratedFDeriv_cons
    (hf := ((u.smooth ⊤).contDiffAt).isSymmSndFDerivAt (by simp))


end SchwartzMap

/-! ### Test functions as Schwartz functions -/

namespace Rd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real test function `φ` on an open set `Ω` as a complex Schwartz function on `V`,
`x ↦ (φ x : ℂ)`: it is smooth with compact support (Mathlib's
`HasCompactSupport.toSchwartzMap`). -/
noncomputable def testSchwartz {Ω : Opens V} (φ : 𝓓(Ω, ℝ)) : 𝓢(V, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((φ x : ℝ) : ℂ))
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

/-- The values of `Rd.testSchwartz φ` are those of `φ`. -/
@[simp]
theorem testSchwartz_apply {Ω : Opens V} (φ : 𝓓(Ω, ℝ)) (x : V) :
    testSchwartz φ x = ((φ x : ℝ) : ℂ) :=
  rfl

/-- The directional derivative of a test function is the derivative of the function:
`∂_a φ(x) = Dφ(x) a`. -/
theorem lineDerivOp_testFunction_apply {Ω : Opens V} (φ : 𝓓(Ω, ℝ)) (a x : V) :
    (∂_{a} φ) x = fderiv ℝ φ x a := by
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ le_top]

/-- Passing to complex values commutes with directional derivatives:
`∂_a (φ : ℂ) = (∂_a φ : ℂ)`. -/
theorem lineDerivOp_testSchwartz {Ω : Opens V} (φ : 𝓓(Ω, ℝ)) (a : V) :
    ∂_{a} (testSchwartz φ) = testSchwartz (∂_{a} φ) := by
  ext x
  have hd : HasFDerivAt (fun y => ((φ y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, testSchwartz_apply,
    lineDerivOp_testFunction_apply]
  exact congrArg (fun L : V →L[ℝ] ℂ => L a) hd.fderiv


end Rd

namespace TestFunction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens V}

/-- Directional derivatives of a test function commute: `∂_a ∂_b φ = ∂_b ∂_a φ`, read off the
complex Schwartz function `Rd.testSchwartz φ` (`SchwartzMap.lineDerivOp_comm`). -/
theorem lineDerivOp_comm (φ : 𝓓(Ω, ℝ)) (a b : V) : ∂_{a} (∂_{b} φ) = ∂_{b} (∂_{a} φ) := by
  have h := SchwartzMap.lineDerivOp_comm (Rd.testSchwartz φ) a b
  simp only [Rd.lineDerivOp_testSchwartz] at h
  ext x
  have hx := congrArg (fun u : 𝓢(V, ℂ) => u x) h
  simp only [Rd.testSchwartz_apply, Complex.ofReal_inj] at hx
  exact hx

/-- A directional derivative commutes with every iterated directional derivative of a test
function: `∂_a ∂^v φ = ∂^v ∂_a φ`. -/
theorem lineDerivOp_iteratedLineDerivOp_comm {k : ℕ} (φ : 𝓓(Ω, ℝ)) (a : V) (v : Fin k → V) :
    ∂_{a} (∂^{v} φ) = ∂^{v} (∂_{a} φ) :=
  LineDeriv.lineDerivOp_iteratedLineDerivOp_comm_of (fun a b x => lineDerivOp_comm x a b) a v φ

end TestFunction

