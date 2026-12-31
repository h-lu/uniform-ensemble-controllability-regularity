module

public import Ens.Truncate
public import Ens.Polynomial
public import Mathlib.LinearAlgebra.SModEq.Basic

/-! Spectral classes represented modulo the range of a shifted power. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

abbrev V (n : ℕ) := Vec ℂ n
abbrev Op (n : ℕ) := Module.End ℂ (V n)
abbrev Square (n : ℕ) := Mat ℂ n n
abbrev Block (n m : ℕ) := Fin m → V n

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

def op (D : Square n) : Op n := Matrix.toEuclideanLin D

def shift (T : Op n) (z : ℂ) := T - algebraMap ℂ (Op n) z

def lost (T : Op n) (z : ℂ) (L : ℕ) := LinearMap.range (shift T z ^ L)

theorem shift_eval (T : Op n) (z) : shift T z = aeval T (Polynomial.X - C z) := by
  simp [shift]

theorem shift_apply (T : Op n) (z) (a) : shift T z a = T a - z • a := rfl

theorem lost_le (h : j ≤ k) : lost T z k ≤ lost T z j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [lost,pow_add]
  exact LinearMap.range_comp_le_range _ _

theorem lost_of_dvd {P : Polynomial ℂ} (h : (Polynomial.X - C z)^L ∣ P)
    (T : Op n) (a : V n) : (aeval T P) a ∈ lost T z L := by
  obtain ⟨Q,rfl⟩ := h
  rw [map_mul,map_pow,← shift_eval]
  exact ⟨_,rfl⟩

theorem shift_comm (P : Polynomial ℂ) (k) (T : Op n) (z) :
    Commute (aeval T P) (shift T z ^ k) := by
  rw [shift_eval,← map_pow]
  exact (Commute.all _ _).map (aeval T)

theorem aeval_mod (h : a ≡ b [SMOD lost T z L]) (P : Polynomial ℂ) :
    aeval T P a ≡ aeval T P b [SMOD lost T z L] := by
  rw [SModEq.sub_mem,← map_sub]
  obtain ⟨w,hw⟩ := SModEq.sub_mem.mp h
  rw [← hw,← mul_apply_eq_comp,(shift_comm P L T z).eq]
  exact ⟨_,rfl⟩

theorem pow_mod (h : a ≡ b [SMOD lost T z L]) (k : ℕ) :
    (shift T z ^ k) a ≡ (shift T z ^ k) b [SMOD lost T z L] := by
  rw [shift_eval,← map_pow]
  exact aeval_mod h _

def rep (u : Jet L) : Polynomial ℂ :=
  ∑ i : Fin L, monomial i.val (u i)

theorem rep_coeff (u : Jet L) (i : Fin L) : (rep u).coeff i.val = u i := by
  simp [rep,coeff_monomial,Finsupp.single_apply,Fin.val_inj]

theorem rep_div (L : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    Polynomial.X^L ∣ taylor z P - rep (jet L P z) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,rep_coeff _ ⟨i,hi⟩]
  exact sub_self _

def evalJet (T : Op n) (z : ℂ) (u : Jet L) : Op n := aeval (shift T z) (rep u)

theorem evalJet_apply (T : Op n) (z) (u : Jet L) (a : V n) :
    evalJet T z u a = ∑ i : Fin L, u i • (shift T z ^ i.val) a := by
  simp only [evalJet,rep,map_sum,LinearMap.sum_apply,aeval_monomial,mul_apply_eq_comp,
    algebraMap_end_apply]

theorem evalJet_jet (T : Op n) (z : ℂ) (L : ℕ) (P : Polynomial ℂ) (a : V n) :
    evalJet T z (jet L P z) a ≡ aeval T P a [SMOD lost T z L] := by
  have e : aeval (shift T z) (taylor z P) = aeval T P := by
    rw [taylor_apply,aeval_comp,map_add,aeval_X,aeval_C,shift,sub_add_cancel]
  obtain ⟨Q,h⟩ := rep_div L P z
  symm
  rw [SModEq.sub_mem,← e,evalJet,← LinearMap.sub_apply,← map_sub,h,map_mul,map_pow,aeval_X]
  exact ⟨_,rfl⟩

theorem evalJet_mod (h : a ≡ b [SMOD lost T z L]) (u : Jet L) :
    evalJet T z u a ≡ evalJet T z u b [SMOD lost T z L] := by
  rw [evalJet_apply,evalJet_apply]
  exact SModEq.sum fun i _ => (pow_mod h i.val).smul _

theorem evalJet_prod (T : Op n) (z : ℂ) (u v : Jet L) (a) :
    evalJet T z (Trunc.prod u v) a ≡ evalJet T z u (evalJet T z v a) [SMOD lost T z L] := by
  obtain ⟨P,rfl⟩ := jet_surj z u
  obtain ⟨Q,rfl⟩ := jet_surj z v
  rw [← jet_mul]
  refine (evalJet_jet _ _ _ _ _).trans ?_
  rw [map_mul,mul_apply_eq_comp]
  exact (aeval_mod (evalJet_jet T z L Q a).symm P).trans
    (evalJet_jet T z L P _).symm


def combine (T : Op n) (z : ℂ) (B : Block n m) (v : Col L m) :=
  ∑ j, evalJet T z (v j) (B j)

theorem combine_mod {B C : Block n m} (h : ∀ j, B j ≡ C j [SMOD lost T z L])
    (u : Col L m) : combine T z B u ≡ combine T z C u [SMOD lost T z L] :=
  SModEq.sum fun j _ => evalJet_mod (h j) _

theorem combine_times (T : Op n) (z) (B : Block n m) (u : Col L m) (a : Jet L) :
    combine T z B (times u a) ≡ evalJet T z a (combine T z B u) [SMOD lost T z L] := by
  rw [combine,combine,map_sum]
  exact SModEq.sum fun j _ => by
    rw [times,Trunc.prod_comm]
    exact evalJet_prod _ _ _ _ _

theorem combine_annihilate {B : Block n m} {u : Col L m}
    (h : combine T z B u ∈ lost T z L) (a : Jet L) : combine T z B (times u a) ∈ lost T z L := by
  rw [← SModEq.zero]
  refine (combine_times _ _ _ _ _).trans ?_
  simpa only [map_zero] using evalJet_mod (SModEq.zero.mpr h) a

theorem combine_add (T : Op n) (z) (B : Block n m) (u v : Col L m) :
    combine T z B (u+v) = combine T z B u + combine T z B v := by
  simp [combine,evalJet_apply,add_smul,Finset.sum_add_distrib]

theorem combine_smul (T : Op n) (z) (B : Block n m) (c : ℂ) (u : Col L m) :
    combine T z B (c • u) = c • combine T z B u := by
  simp [combine,evalJet_apply,Finset.smul_sum,mul_smul]

theorem combine_plus (T : Op n) (z) (B C : Block n m) (u : Col L m) :
    combine T z (B+C) u = combine T z B u + combine T z C u := by
  simp [combine,Finset.sum_add_distrib]

def onPolys (T : Op n) (B : Block n m) (P : Pol m) :=
  ∑ j, aeval T (P j) (B j)

theorem combine_jets (T : Op n) (z) (B : Block n m) (P : Pol m) :
    combine T z B (jets L P z) ≡ onPolys T B P [SMOD lost T z L] :=
  SModEq.sum fun _ _ => evalJet_jet _ _ _ _ _

end Primary
end Ensemble

