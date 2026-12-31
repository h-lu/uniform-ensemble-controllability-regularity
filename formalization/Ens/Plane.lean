module

public import Ens.Template
public import Mathlib.Tactic.FinCases

/-! Common planar coordinate for the affine realizations. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

def plane : Vec ℝ 2 →ₗ[ℝ] ℂ where
  toFun x := ⟨x 0,x 1⟩
  map_add' x y := by rfl
  map_smul' c x := by apply Complex.ext <;> simp

theorem plane_inj : Function.Injective plane := by
  intro x y h
  have h1 : x 0 = y 0 := congrArg Complex.re h
  have h2 : x 1 = y 1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h1
  · exact h2

def node (j : Fin n) : ℂ := ⟨-((j.val:ℝ)+1),1⟩

theorem node_neg (j : Fin n) : (node j).re < 0 := by
  simp only [node,neg_neg_iff_pos]
  positivity

theorem node_distinct {i j : Fin n} (h : (node i).re = (node j).re) : i = j := by
  simpa [node,Fin.ext_iff] using h

theorem node_inj : Function.Injective (node (n := n)) := fun _ _ h =>
  node_distinct (congrArg Complex.re h)

theorem small_plane (hc : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : S, ‖t • plane x‖ < δ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    plane.continuous_of_finiteDimensional.continuousOn
  let t := δ / (|C|+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,fun x => ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  exact (mul_lt_mul_of_pos_left ((hC _ x.2).trans_lt
    ((le_abs_self C).trans_lt (lt_add_one _))) ht).trans_eq
      (div_mul_cancel₀ δ (by positivity))

def up (t : ℝ) (x : Vec ℝ 2) := 1 + (t • plane x).im

theorem up_smooth (t : ℝ) : ContDiff ℝ ∞ (up t) :=
  contDiff_const.add (Complex.imCLM.contDiff.comp (t • plane.toContinuousLinearMap).contDiff)

def shift (t : ℝ) (j : Fin n) (x : S) := t • plane x + node j

theorem shift_img (t : ℝ) (j : Fin n) (x : S) : (shift t j x).im = up t x := by
  simp [shift,up,node,add_comm]

theorem shift_dist (t : ℝ) (j : Fin n) (x : S) :
    dist (shift t j x) (node j) = ‖t • plane x‖ := by
  rw [shift,dist_eq_norm,add_sub_cancel_right]

theorem shift_cont (t : ℝ) (j : Fin n) : Continuous (shift (S := S) t j) :=
  by unfold shift; exact (continuous_const (y := t) |>.smul
    (plane.continuous_of_finiteDimensional.comp continuous_subtype_val)).add continuous_const

theorem shift_inj {t : ℝ} (ht : 0 < t) (j : Fin n) : Function.Injective (shift (S := S) t j) :=
  fun _ _ h => Subtype.ext (plane_inj (smul_right_injective _ ht.ne' (add_right_cancel h)))

end Ensemble

