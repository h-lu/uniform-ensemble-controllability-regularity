module

public import Ens.Statement

/-! Matrix fields acting on continuous profiles. The same column vector is used at every point. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

/-- Matrix multiplication, as a joint continuous function of the matrix and vector. -/
theorem continuous_mulVec {Y : Type*} [TopologicalSpace Y] {D : Y → Mat K n m}
    {v : Y → Vec K m} (hD : Continuous D) (hv : Continuous v) :
    Continuous fun y => Matrix.toEuclideanLin (D y) (v y) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => K)).comp
    (hD.matrix_mulVec ((PiLp.continuous_ofLp 2 (fun _ : Fin m => K)).comp hv))

variable [CompactSpace X]

/-- The multiplication operator associated with a matrix field. -/
def act (B : C(X, Mat K n m)) : C(X, Vec K m) →L[K] C(X, Vec K n) where
  toFun f := ⟨fun x => Matrix.toEuclideanLin (B x) (f x),
    continuous_mulVec B.continuous f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun x => map_add (Matrix.toEuclideanLin (B x)) _ _
  map_smul' c _ := ContinuousMap.ext fun x => map_smul (Matrix.toEuclideanLin (B x)) c _
  cont := ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_mulVec (B.continuous.comp continuous_snd) (continuous_fst.eval continuous_snd)

@[simp] theorem act_apply (B : C(X, Mat K n m)) (f : C(X, Vec K m)) (x : X) :
    act B f x = Matrix.toEuclideanLin (B x) (f x) := rfl

@[simp] theorem act_one (f : C(X, Vec K n)) : act 1 f = f := by
  ext x : 1
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

theorem act_mul (A D : C(X, Mat K n n)) (f : C(X, Vec K n)) :
    act (A * D) f = act A (act D f) := by
  ext x : 1
  simp only [act_apply, ContinuousMap.mul_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply]

theorem act_smul {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra 𝕜 K]
    (c : 𝕜) (B : C(X, Mat K n m)) (f : C(X, Vec K m)) :
    act (c • B) f = c • act B f := by
  ext x : 1
  change WithLp.toLp 2 ((c • B x) *ᵥ (f x).ofLp) =
    c • WithLp.toLp 2 (B x *ᵥ (f x).ofLp)
  rw [Matrix.smul_mulVec]
  rfl

/-- Evaluation of a matrix field on one fixed vector field. -/
def actOn (f : C(X, Vec K m)) : C(X, Mat K n m) →L[K] C(X, Vec K n) where
  toFun B := act B f
  map_add' B D := by
    ext x : 1
    simp only [act_apply, ContinuousMap.add_apply, map_add, LinearMap.add_apply]
  map_smul' c B := act_smul c B f
  cont := ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_mulVec (continuous_fst.eval continuous_snd) (f.continuous.comp continuous_snd)

@[simp] theorem actOn_apply (B : C(X, Mat K n m)) (f : C(X, Vec K m)) :
    actOn f B = act B f := rfl

/-- Input columns combined with a single constant vector. -/
def input (B : C(X, Mat K n m)) : Vec K m →L[K] C(X, Vec K n) :=
  (act B).comp (ContinuousLinearMap.const K X)

@[simp] theorem input_apply (B : C(X, Mat K n m)) (v : Vec K m) (x : X) :
    input B v x = Matrix.toEuclideanLin (B x) v := rfl

/-- The k-th power of the drift acting on an input column combination. -/
def orbit (A : C(X, Mat K n n)) (B : C(X, Mat K n m)) (k : ℕ) (v : Vec K m) :=
  act (A^k) (input B v)

theorem orbit_succ (A : C(X, Mat K n n)) (B : C(X, Mat K n m)) (k : ℕ) (v : Vec K m) :
    orbit A B (k+1) v = act A (orbit A B k v) := by
  rw [orbit, pow_succ', act_mul, orbit]

theorem continuous_orbit (A : C(X, Mat K n n)) (k : ℕ) (v : Vec K m) :
    Continuous fun B : C(X, Mat K n m) => orbit A B k v :=
  (act (A^k)).continuous.comp ((actOn (n := n) (ContinuousMap.const X v)).continuous)

end Ensemble

