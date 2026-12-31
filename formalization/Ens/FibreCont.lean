module

public import Ens.FibreOp

/-! Joint continuity and evaluation in representatives of spectral classes. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

abbrev Tuple (X : Type u) [MetricSpace X] (n m : ℕ) := Fin m → C(X,V n)

def atX (B : Tuple X n m) (x : X) : Block n m := fun j => B j x

section

variable {Y : Type*} [TopologicalSpace Y] {F : Y → Square n} {u : Y → V n}
    {f : Y → ℂ} {g : Y → Jet L} {A : Y → Block n m} {G : Y → Col L m}

theorem op_cont (hF : Continuous F) (hu : Continuous u) :
    Continuous fun y => op (F y) (u y) :=
  continuous_mulVec hF hu

theorem shift_cont (hF : Continuous F) (hf : Continuous f) (hu : Continuous u) :
    Continuous fun y => shift (op (F y)) (f y) (u y) :=
  (op_cont hF hu).sub (hf.smul hu)

theorem power_cont (hF : Continuous F) (hf : Continuous f) (hu : Continuous u) (k : ℕ) :
    Continuous fun y => (shift (op (F y)) (f y)^k) (u y) := by
  induction k with
  | zero => simpa using! hu
  | succ k ih => simp only [pow_succ',mul_apply_eq_comp]; exact shift_cont hF hf ih

theorem evalJet_cont (hF : Continuous F) (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) :
    Continuous fun y => evalJet (op (F y)) (f y) (g y) (u y) := by
  simp only [evalJet_apply]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hg).smul
    (power_cont hF hf hu _)

theorem combine_cont (hF : Continuous F) (hf : Continuous f) (hA : Continuous A)
    (hG : Continuous G) :
    Continuous fun y => combine (op (F y)) (f y) (A y) (G y) :=
  continuous_finsetSum _ fun i _ => evalJet_cont hF hf
    ((continuous_apply i).comp hG) ((continuous_apply i).comp hA)

theorem atX_cont (B : Tuple X n m) : Continuous (atX B) :=
  continuous_pi fun i => (B i).continuous

theorem atX_cont_both [CompactSpace X] {B : Y → Tuple X n m} {x : Y → X}
    (hB : Continuous B) (hx : Continuous x) : Continuous fun y => atX (B y) (x y) :=
  continuous_pi fun i => ((continuous_apply i).comp hB).eval hx

end

variable [CompactSpace X]

theorem aeval_at (D : C(X,Square n)) (P : Polynomial ℂ) (f : C(X,V n)) (x : X) :
    (aeval (act D) P f) x = aeval (op (D x)) P (f x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,add_apply,ContinuousMap.add_apply,LinearMap.add_apply,hp,hq]
  | monomial k c =>
    rw [aeval_mono,ContinuousMap.smul_apply,act_apply,ContinuousMap.pow_apply,aeval_monomial,
      mul_apply_eq_comp,algebraMap_end_apply,Matrix.toEuclideanLin,Matrix.toLpLin_pow]
    rfl

def form (D : C(X,Square n)) (B : Tuple X n m) (P : Pol m) :=
  generate D (ofColumns B) P

theorem form_apply (D : C(X,Square n)) (B : Tuple X n m) (P : Pol m) (x) :
    form D B P x = onPolys (op (D x)) (atX B x) P := by
  rw [form,generate_apply,column_ofColumns,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => aeval_at _ _ _ _

theorem form_cont (D : C(X,Square n)) (P : Pol m) :
    Continuous fun B : Tuple X n m => form D B P := by
  simp only [form,generate_apply,column_ofColumns]
  exact continuous_finsetSum _ fun i _ => (aeval (act D) (P i)).continuous.comp (continuous_apply i)

end Primary
end Ensemble

