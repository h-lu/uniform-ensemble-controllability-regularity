module

public import Ens.Dbar

/-! Real-coordinate partials and the finite antiholomorphic contraction of a real jet. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Complex
variable {U : Set ℂ} {j k s : ℕ} {z : ℂ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Directions (j : ℕ) := Fin j → Bool

def axis (b : Bool) : ℂ := if b then I else 1

@[simp] theorem axis_norm (b) : ‖axis b‖ = 1 := by cases b <;> simp [axis]

def jetAt (v : Directions j) :
    (ℂ [×j]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ E (axis ∘ v)

theorem partial_post (L : E →L[ℝ] ℂ) {f : ℂ → E} (hf : ContDiffAt ℝ s f z)
    (hj : j ≤ s) (v : Directions j) : realPartial v (L ∘ f) z = L (realPartial v f z) := by
  unfold realPartial
  rw [L.iteratedFDeriv_comp_left hf (by exact_mod_cast hj)]
  rfl

theorem partial_zero (v : Directions 0) (f : ℂ → E) (z : ℂ) : realPartial v f z = f z := by
  simp only [realPartial,iteratedFDeriv_zero_apply]

theorem partial_succ {f : ℂ → E} (hf : ContDiffAt ℝ s f z) (hj : j < s)
    (b : Bool) (v : Directions j) :
    realPartial (Fin.cons b v) f z = fderiv ℝ (realPartial v f) z (axis b) := by
  have hd := hf.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  have hh : HasFDerivAt (realPartial v f) ((jetAt (E := E) v).comp
      (fderiv ℝ (iteratedFDeriv ℝ j f) z)) z := (jetAt (E := E) v).hasFDerivAt.comp z hd.hasFDerivAt
  rw [hh.fderiv]
  unfold realPartial
  rw [iteratedFDeriv_succ_apply_left,ContinuousLinearMap.comp_apply]
  have h : Fin.tail (fun i => if (Fin.cons b v : Directions (j+1)) i then I else (1:ℂ)) = axis ∘ v := by
    funext i
    simp only [Fin.tail,Fin.cons_succ,Function.comp_apply,axis]
  rw [h,Fin.cons_zero]
  rfl

theorem partial_differentiable {f : ℂ → E} (hf : ContDiffAt ℝ s f z) (hj : j < s)
    (v : Directions j) : DifferentiableAt ℝ (realPartial v f) z :=
  (jetAt (E := E) v).differentiableAt.comp z
    (hf.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast hj))

def axisSlice (j : ℕ) (b : Bool) : (Directions (j+1) → ℂ) →L[ℂ] (Directions j → ℂ) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Fin.cons b v)

/-- The same fixed contraction applies to all jets of a given order. -/
def dbEval : (j : ℕ) → (Directions j → ℂ) →L[ℂ] ℂ
  | 0 => ContinuousLinearMap.proj (fun _ => false)
  | j+1 => (2:ℂ)⁻¹ • ((dbEval j).comp (axisSlice j false) +
      I • (dbEval j).comp (axisSlice j true))

theorem dbEval_succ (j : ℕ) (p : Directions (j+1) → ℂ) :
    dbEval (j+1) p = (2:ℂ)⁻¹ * (dbEval j (fun v => p (Fin.cons false v)) +
      I * dbEval j (fun v => p (Fin.cons true v))) := by
  rw [dbEval]; rfl

theorem dbJ_eq_eval {f : ℂ → ℂ} (ho : IsOpen U) (hf : ContDiffOn ℝ s f U) (hj : j ≤ s) :
    EqOn (dbJ j f) (fun x => dbEval j (fun v => realPartial v f x)) U := by
  induction j with
  | zero =>
    intro z _
    rw [dbEval]
    exact (partial_zero (fun _ => false) f z).symm
  | succ j ih =>
    intro z hz
    let P (x : ℂ) (v : Directions j) := realPartial v f x
    have hf' := hf.contDiffAt (ho.mem_nhds hz)
    have hd (v : Directions j) := partial_differentiable hf' hj v
    have h0 : HasFDerivAt P (ContinuousLinearMap.pi fun v => fderiv ℝ (realPartial v f) z) z :=
      hasFDerivAt_pi.mpr fun v => (hd v).hasFDerivAt
    have hh : HasFDerivAt (fun x => dbEval j (fun v => realPartial v f x))
        (((dbEval j).restrictScalars ℝ).comp
          (ContinuousLinearMap.pi fun v : Directions j => fderiv ℝ (realPartial v f) z)) z :=
      ((dbEval j).restrictScalars ℝ).hasFDerivAt.comp z h0
    dsimp only
    rw [dbJ_succ,db_congr ho (ih (by omega)) hz,db_apply,hh.fderiv,dbEval_succ]
    simp_rw [partial_succ hf' hj]
    rfl

end Ensemble

