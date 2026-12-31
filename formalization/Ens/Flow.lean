module

public import Ens.Action
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The exponential of a continuous field and its time derivative. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

open NormedSpace

-- Expose to typeclass search the definitionally identical Frobenius topology.
local instance : NormedRing C(X, Mat K n n) := ContinuousMap.instNormedRing
local instance : NormedAlgebra ℝ C(X, Mat K n n) := ContinuousMap.instNormedAlgebra
local instance : NormedAlgebra ℚ C(X, Mat K n n) := ContinuousMap.instNormedAlgebra
local instance : CompleteSpace C(X, Mat K n n) :=
  ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace

variable (A : C(X, Mat K n n)) (f : C(X, Vec K n))

private def matEval (x : X) : C(X, Mat K n n) →+* Mat K n n where
  toFun F := F x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem exp_apply (x : X) : exp A x = exp (A x) :=
  map_exp (matEval x) (ContinuousMap.evalCLM ℝ (M := Mat K n n) x).continuous A

/-- Evolution over a real time interval, before evaluation at any parameter. -/
def flow (t : ℝ) := act (exp (t • A)) f

theorem flow_apply (t : ℝ) (x : X) :
    flow A f t x = Matrix.toEuclideanLin (exp (t • A x)) (f x) := by
  rw [flow, act_apply, exp_apply, ContinuousMap.smul_apply]

@[simp] theorem flow_zero : flow A f 0 = f := by
  ext x : 1
  rw [flow_apply, zero_smul, exp_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rfl

theorem flow_hasDerivAt (t : ℝ) :
    HasDerivAt (flow A f) (flow A (act A f) t) t := by
  have h := ((actOn (n := n) f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const A t)
  rw [flow, ← act_mul]
  exact h

theorem continuous_flow : Continuous (flow A f) :=
  continuous_iff_continuousAt.mpr fun t => (flow_hasDerivAt A f t).continuousAt

theorem flow_mem {S : Submodule K C(X, Vec K n)} (hS : IsClosed (S : Set C(X, Vec K n)))
    (hf : ∀ k : ℕ, act (A^k) f ∈ S) (t : ℝ) : flow A f t ∈ S := by
  have hsum := (actOn (n := n) f).hasSum (expSeries_hasSum_exp (𝕂 := ℝ) (t • A))
  refine hS.mem_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  apply S.sum_mem
  intro k _
  erw [expSeries_apply_eq, smul_pow, actOn_apply, act_smul, act_smul]
  exact S.smul_of_tower_mem _ (S.smul_of_tower_mem _ (hf k))

end Ensemble

