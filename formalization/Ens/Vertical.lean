module

public import Ens.Taylor
public import Ens.Parts

/-! The vertical coordinate, its moments and the powers of the antiholomorphic derivative. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff Real ComplexConjugate
variable {Q U : Set ℂ} {n q h j : ℕ} {f g : ℂ → ℂ} {R : ℝ}

def vertical (a : ℝ → ℝ) (z : ℂ) := (a z.im : ℂ)

def vp (k : ℕ) := vertical (fun y => y^k)

def kappa := I / 2

theorem kappa_ne : kappa ≠ 0 := div_ne_zero I_ne_zero (by norm_num)

theorem vertical_smooth {a : ℝ → ℝ} {s : WithTop ℕ∞} (ha : ContDiff ℝ s a) :
    ContDiff ℝ s (vertical a) := ofRealCLM.contDiff.comp (ha.comp imCLM.contDiff)

theorem vp_smooth (n : ℕ) : ContDiff ℝ ∞ (vp n) :=
  vertical_smooth (contDiff_id.pow n)

theorem dbJ_inf (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (dbJ n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [dbJ_succ]
    exact contDiffOn_univ.mp (db_smooth isOpen_univ ih.contDiffOn (by simp))

theorem db_vertical {a : ℝ → ℝ} (ha : Differentiable ℝ a) :
    db (vertical a) = fun z => kappa * vertical (deriv a) z := by
  funext z
  have hd := ((ha z.im).hasDerivAt.ofReal_comp.hasFDerivAt.comp z imCLM.hasFDerivAt)
  rw [db_apply]
  unfold vertical kappa
  rw [show (fun z => (a z.im : ℂ)) = (fun y => (a y : ℂ)) ∘ im from rfl,hd.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  ring

theorem dbJ_vertical {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    dbJ n (vertical a) = fun z => kappa^n * vertical (iteratedDeriv n a) z := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h1 : ContDiff ℝ n (deriv a) := (show ContDiff ℝ ((n:WithTop ℕ∞)+1) a by simpa).deriv'
    rw [dbJ_succ',db_vertical (ha.differentiable (by simp)),iteratedDeriv_succ']
    funext z
    rw [dbJ_const_mul isOpen_univ _ (vertical_smooth h1).contDiffOn le_rfl (mem_univ z),
      ih h1,pow_succ']
    ring

theorem dbJ_vp (n : ℕ) (z : ℂ) : dbJ n (vp n) z = kappa^n * n.factorial := by
  rw [vp,dbJ_vertical (a := fun y => y^n) (contDiff_id.pow n)]
  simp [vertical,iteratedDeriv_pow,Nat.descFactorial_self]

theorem dbJ_const (a : ℂ) (hf : ContDiff ℝ n f) :
    dbJ n (a • f) = a • dbJ n f :=
  funext fun z => dbJ_const_mul isOpen_univ a hf.contDiffOn le_rfl (mem_univ z)

theorem dbJ_times_ev (hf : ContDiff ℝ n f) (P : Polynomial ℂ) :
    dbJ n (f * ev P) = dbJ n f * ev P :=
  funext fun z => dbJ_mul_holo isOpen_univ hf.contDiffOn
    (ev_entire P).differentiableOn le_rfl (mem_univ z)

theorem dbJ_minus (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    dbJ n (f-g) = dbJ n f - dbJ n g :=
  funext fun z => dbJ_sub isOpen_univ hf.contDiffOn hg.contDiffOn le_rfl (mem_univ z)

end Ensemble

