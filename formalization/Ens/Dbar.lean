module

public import Ens.Statement
public import SeveralComplexVariables.CauchyPompeiu
public import Mathlib.Analysis.Complex.Conformal

/-! The normalized antiholomorphic derivative in §9. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Complex SeveralComplexVariables
variable {U : Set ℂ} {f g : ℂ → ℂ} {z : ℂ} {s j k : ℕ}

def db (f : ℂ → ℂ) (z : ℂ) := dbarAlong (fderiv ℝ f z) (1 : ℂ)

def dbJ (j : ℕ) (f : ℂ → ℂ) := db^[j] f

@[simp] theorem dbJ_zero (f : ℂ → ℂ) : dbJ 0 f = f := rfl

theorem dbJ_succ (j : ℕ) (f : ℂ → ℂ) : dbJ (j+1) f = db (dbJ j f) :=
  Function.iterate_succ_apply' db j f

theorem dbJ_succ' (j : ℕ) (f : ℂ → ℂ) : dbJ (j+1) f = dbJ j (db f) := rfl

theorem dbJ_add (j k : ℕ) (f : ℂ → ℂ) : dbJ (j+k) f = dbJ j (dbJ k f) :=
  Function.iterate_add_apply db j k f

theorem db_apply (f : ℂ → ℂ) (z : ℂ) :
    db f z = (2:ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
  simp only [db,dbarAlong,smul_eq_mul,mul_one]

theorem db_CR (hf : DifferentiableAt ℝ f z) :
    db f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [db,dbarAlong_eq_zero_iff,differentiableAt_complex_iff_differentiableAt_real,
    and_iff_right hf,smul_eq_mul,mul_one]

theorem db_holo (hf : DifferentiableAt ℂ f z) : db f z = 0 :=
  (db_CR (hf.restrictScalars ℝ)).mpr hf

theorem db_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y * g y) z = db f z * g z + f z * db g z := by
  simp only [db_apply,fderiv_fun_mul hf hg,add_apply,
    smul_apply,smul_eq_mul]
  ring

theorem db_const_mul (a : ℂ) (hf : DifferentiableAt ℝ f z) :
    db (fun y => a * f y) z = a * db f z := by
  rw [db_mul (differentiableAt_const a) hf,db_holo (differentiableAt_const a),zero_mul,zero_add]

theorem db_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y - g y) z = db f z - db g z := by
  rw [db,fderiv_fun_sub hf hg,dbarAlong_sub]
  rfl

theorem db_sum {ι : Type*} {t : Finset ι} {v : ι → ℂ → ℂ}
    (hv : ∀ i ∈ t, DifferentiableAt ℝ (v i) z) :
    db (fun y => ∑ i ∈ t, v i y) z = ∑ i ∈ t, db (v i) z := by
  simp only [db_apply, fderiv_fun_sum hv, sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]

theorem db_congr (ho : IsOpen U) (h : EqOn f g U) : EqOn (db f) (db g) U := by
  intro z hz
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => dbarAlong L 1)
    (Filter.EventuallyEq.fderiv_eq (f₁ := f) (f := g) ((ho.eventually_mem hz).mono (fun _ hy => h hy)))

theorem dbJ_congr (ho : IsOpen U) (h : EqOn f g U) (j : ℕ) :
    EqOn (dbJ j f) (dbJ j g) U := by
  induction j with
  | zero => exact h
  | succ j ih => rw [dbJ_succ,dbJ_succ]; exact db_congr ho ih

theorem db_smooth (ho : IsOpen U) {m n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U)
    (hn : m + 1 ≤ n) : ContDiffOn ℝ m (db f) U := by
  have hd := hf.fderiv_of_isOpen ho hn
  simp only [show db f = _ from funext (db_apply f)]
  exact contDiffOn_const.mul ((hd.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (hd.clm_apply contDiffOn_const)))

theorem dbJ_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ s f U) (hj : k + j ≤ s) :
    ContDiffOn ℝ k (dbJ j f) U := by
  induction j generalizing k with
  | zero => exact hf.of_le (by exact_mod_cast hj)
  | succ j ih =>
    rw [dbJ_succ]
    exact db_smooth ho (ih (k := k+1) (by omega)) (by simp)

theorem dbJ_differentiable (ho : IsOpen U) (hf : ContDiffOn ℝ s f U) (hj : j < s)
    (hz : z ∈ U) : DifferentiableAt ℝ (dbJ j f) z :=
  ((dbJ_smooth (k := 1) ho hf (j := j) (by omega)).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)


theorem dbJ_mul_holo (ho : IsOpen U) (hf : ContDiffOn ℝ s f U) (hg : DifferentiableOn ℂ g U)
    (hj : j ≤ s) : EqOn (dbJ j (fun y => f y * g y)) (fun y => dbJ j f y * g y) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    rw [dbJ_succ,dbJ_succ]
    intro z hz
    have h := (hg z hz).differentiableAt (ho.mem_nhds hz)
    rw [db_congr ho (ih (by omega)) hz,
      db_mul (dbJ_differentiable ho hf hj hz) (h.restrictScalars ℝ),db_holo h,mul_zero,add_zero]

theorem dbJ_sum {ι : Type*} {t : Finset ι} {v : ι → ℂ → ℂ} (ho : IsOpen U)
    (hv : ∀ i ∈ t, ContDiffOn ℝ s (v i) U) (hj : j ≤ s) :
    EqOn (dbJ j (fun y => ∑ i ∈ t, v i y)) (fun y => ∑ i ∈ t, dbJ j (v i) y) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    simp only [dbJ_succ]
    exact (db_congr ho (ih (by omega))).trans (fun _ hz =>
      db_sum (fun i hi => dbJ_differentiable ho (hv i hi) hj hz))

theorem dbJ_sub (ho : IsOpen U) (hf : ContDiffOn ℝ s f U) (hg : ContDiffOn ℝ s g U)
    (hj : j ≤ s) :
    EqOn (dbJ j (fun y => f y - g y)) (fun y => dbJ j f y - dbJ j g y) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    simp only [dbJ_succ]
    exact (db_congr ho (ih (by omega))).trans (fun _ hz =>
      db_sub (dbJ_differentiable ho hf hj hz) (dbJ_differentiable ho hg hj hz))

theorem dbJ_const_mul (ho : IsOpen U) (a : ℂ) (hf : ContDiffOn ℝ s f U) (hj : j ≤ s) :
    EqOn (dbJ j (fun y => a * f y)) (fun y => a * dbJ j f y) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    simp only [dbJ_succ]
    exact (db_congr ho (ih (by omega))).trans (fun _ hz =>
      db_const_mul _ (dbJ_differentiable ho hf hj hz))

end Ensemble

