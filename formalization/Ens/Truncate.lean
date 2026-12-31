module

public import Ens.MovingTaylor

/-! The finite Taylor algebra with the uniform norm on coefficients. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

abbrev Jet (L : ℕ) := Fin L → ℂ
abbrev Col (L m : ℕ) := Fin m → Jet L
abbrev Pol (m : ℕ) := Fin m → Polynomial ℂ

def jet (L : ℕ) (P : Polynomial ℂ) (z : ℂ) : Jet L :=
  fun i => (taylor z P).coeff i.val

def jets (L : ℕ) (A : Pol m) (z : ℂ) : Col L m :=
  fun j => jet L (A j) z

theorem jet_pd (P : Polynomial ℂ) (z : ℂ) (i : Fin L) :
    jet L P z i = (pd i.val P).eval z / i.val.factorial := by
  rw [jet,taylor_coeff,pd,← factorial_smul_hasseDeriv,LinearMap.smul_apply,nsmul_eq_mul,
    eval_mul,eval_natCast,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero i.val)]

@[fun_prop] theorem jet_cont (L : ℕ) (P : Polynomial ℂ) : Continuous (jet L P) := by
  apply continuous_pi
  intro i
  simp only [jet_pd]
  exact (ev_entire _).continuous.div_const _

@[fun_prop] theorem jets_cont (L : ℕ) (A : Pol m) : Continuous (jets L A) :=
  continuous_pi fun _ => jet_cont _ _

@[simp] theorem jet_zero (L z) : jet L 0 z = 0 := by ext; simp [jet]

@[simp] theorem jet_add (L P Q z) : jet L (P+Q) z = jet L P z + jet L Q z := by
  ext; simp [jet]

@[simp] theorem jet_sub (L P Q z) : jet L (P-Q) z = jet L P z - jet L Q z := by
  ext; simp [jet]

@[simp] theorem jets_zero (L z) : jets L (0 : Pol m) z = 0 := by
  funext j; exact jet_zero _ _

@[simp] theorem jets_add (L) (A B : Pol m) (z) :
    jets L (A+B) z = jets L A z + jets L B z := by
  funext j; exact jet_add _ _ _ _

theorem jet_taylor (P z w) : jet L (taylor w P) z = jet L P (z+w) := by
  funext i; rw [jet,jet,taylor_taylor]

theorem jet_surj (z : ℂ) : Function.Surjective fun P => jet L P z := by
  intro v
  let R := ∑ i : Fin L, monomial i.val (v i)
  refine ⟨taylor (-z) R,?_⟩
  funext i
  dsimp only
  rw [jet_taylor,add_neg_cancel,jet,taylor_zero]
  simp [R,coeff_monomial,Finsupp.single_apply,Fin.val_inj]

def atCoeff (v : Jet L) (i : ℕ) := if h : i < L then v ⟨i,h⟩ else 0

def prod (v w : Jet L) : Jet L := fun i =>
  ∑ p ∈ Finset.antidiagonal i.val, atCoeff v p.1 * atCoeff w p.2

def times (v : Col L m) (w : Jet L) : Col L m := fun j => prod (v j) w

@[simp] theorem jet_mul (L P Q z) : jet L (P*Q) z = prod (jet L P z) (jet L Q z) := by
  funext i
  simp only [jet,taylor_mul,coeff_mul,prod]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  simp only [atCoeff,dite_eq_left (show p.1 < L by omega),dite_eq_left (show p.2 < L by omega)]
  rfl

@[fun_prop] theorem prod_cont : Continuous (fun p : Jet L × Jet L => prod p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  simp only [atCoeff,dite_eq_left (show p.1 < L by omega),dite_eq_left (show p.2 < L by omega)]
  fun_prop

theorem times_cont : Continuous (fun p : Col L m × Jet L => times p.1 p.2) :=
  by
    apply continuous_pi
    intro j
    exact prod_cont.comp (f := fun p : Col L m × Jet L => (p.1 j,p.2)) (by fun_prop)


theorem prod_comm (v w : Jet L) : prod v w = prod w v := by
  obtain ⟨P,rfl⟩ := jet_surj 0 v
  obtain ⟨Q,rfl⟩ := jet_surj 0 w
  rw [← jet_mul,← jet_mul,mul_comm]

theorem prod_add (v w u : Jet L) : prod (v+w) u = prod v u + prod w u := by
  obtain ⟨P,rfl⟩ := jet_surj 0 v
  obtain ⟨Q,rfl⟩ := jet_surj 0 w
  obtain ⟨R,rfl⟩ := jet_surj 0 u
  simp only [← jet_mul,← jet_add,add_mul]

@[simp] theorem prod_zero (w : Jet L) : prod 0 w = 0 := by
  have h := prod_add (0 : Jet L) 0 w
  simpa using h.symm

@[simp] theorem zero_prod (w : Jet L) : prod w 0 = 0 := by rw [prod_comm,prod_zero]

theorem prod_smul {D : Type*} [DistribSMul D ℂ] [IsScalarTower D ℂ ℂ]
    (d : D) (w u : Jet L) : prod (d • w) u = d • prod w u := by
  funext i
  simp only [prod,Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  simp only [atCoeff,dite_eq_left (show p.1 < L by omega),Pi.smul_apply,smul_mul_assoc]

@[simp] theorem prod_one (v : Jet L) (z) : prod v (jet L 1 z) = v := by
  obtain ⟨P,rfl⟩ := jet_surj z v
  rw [← jet_mul,mul_one]

@[simp] theorem times_one (v : Col L m) (z) : times v (jet L 1 z) = v :=
  funext fun _ => prod_one _ _

@[simp] theorem times_zero (v : Col L m) : times v 0 = 0 :=
  funext fun _ => zero_prod _

theorem times_add (v w : Col L m) (u : Jet L) :
    times (v+w) u = times v u + times w u :=
  funext fun _ => prod_add _ _ _

theorem times_sub (v : Col L m) (u w : Jet L) :
    times v (u-w) = times v u - times v w := by
  funext i
  simp only [times,Pi.sub_apply,eq_sub_iff_add_eq,prod_comm (v i),← prod_add,sub_add_cancel]

theorem times_smul {D : Type*} [DistribSMul D ℂ] [IsScalarTower D ℂ ℂ]
    (d : D) (w : Col L m) (u : Jet L) : times (d • w) u = d • times w u :=
  funext fun _ => prod_smul _ _ _

def mulCol (v : Pol m) (q : Polynomial ℂ) : Pol m := fun j => v j * q

theorem jets_mulCol (L) (v : Pol m) (q : Polynomial ℂ) (z) :
    jets L (mulCol v q) z = times (jets L v z) (jet L q z) :=
  funext fun _ => jet_mul _ _ _ _

end Trunc
end Ensemble

