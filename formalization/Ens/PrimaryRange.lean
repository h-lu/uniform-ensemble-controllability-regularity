module

public import Ens.FibreStar
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Powers of distinct linear factors and joint primary ranges. -/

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

theorem primary_ker (T : Op n) (z) :
    T.maxGenEigenspace z = LinearMap.ker (shift T z ^ n) := by
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank,finrank_euclideanSpace_fin,
    End.genEigenspace_nat]
  rfl

theorem ker_sub_primary (T : Op n) (z) (k) :
    LinearMap.ker (shift T z ^ k) ≤ T.maxGenEigenspace z := by
  have h := (T.genEigenspace z).monotone (show (k:ℕ) ≤ (⊤:ℕ∞) by simp)
  rw [End.genEigenspace_nat] at h
  exact h

theorem primary_spectrum (ha : a ∈ T.maxGenEigenspace z) (hne : a ≠ 0) :
    z ∈ spectrum ℂ T := by
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank] at ha
  apply End.hasEigenvalue_iff_mem_spectrum.mp
  apply End.hasEigenvalue_of_hasGenEigenvalue (k := finrank ℂ (V n))
  apply End.hasGenEigenvalue_iff.mpr
  intro he
  rw [he,Submodule.mem_bot] at ha
  exact hne ha

theorem primary_induction (T : Op n) {p : V n → Prop}
    (h : ∀ z ∈ spectrum ℂ T, ∀ a ∈ T.maxGenEigenspace z, p a)
    (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a+b)) (a) : p a := by
  refine Submodule.iSup_induction T.maxGenEigenspace (motive := p) (x := a)
    (by rw [End.iSup_maxGenEigenspace_eq_top T]; trivial)
    (fun z b hb => ?_) h0 hadd
  by_cases he : b = 0
  · rwa [he]
  exact h z (primary_spectrum hb he) b hb

theorem split_coprime {p q : Polynomial ℂ} (h : IsCoprime p q) (T : Op n) (a : V n) :
    ∃ b c, a = aeval T p b + aeval T q c ∧
      (a ∈ LinearMap.range (aeval T q) → b ∈ LinearMap.range (aeval T q)) ∧
      (a ∈ LinearMap.range (aeval T p) → c ∈ LinearMap.range (aeval T p)) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨aeval T u a,aeval T v a,?_,?_,?_⟩
  · rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← LinearMap.add_apply,
      ← map_mul,← map_mul,← map_add,mul_comm p,mul_comm q,h,map_one,one_apply_eq_self]
  · rintro ⟨w,rfl⟩
    exact ⟨aeval T u w,by rw [← mul_apply_eq_comp,← mul_apply_eq_comp,
      ← map_mul,← map_mul,mul_comm]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨aeval T v w,by rw [← mul_apply_eq_comp,← mul_apply_eq_comp,
      ← map_mul,← map_mul,mul_comm]⟩

theorem coprime_range {p q : Polynomial ℂ} (h : IsCoprime p q)
    (hp : a ∈ LinearMap.range (aeval T p)) (hq : a ∈ LinearMap.range (aeval T q)) :
    a ∈ LinearMap.range (aeval T (p*q)) := by
  obtain ⟨b,c,he,hb,hc⟩ := split_coprime h T a
  obtain ⟨u,hu⟩ := hb hq
  obtain ⟨v,hv⟩ := hc hp
  refine ⟨u+v,?_⟩
  rw [map_add,map_mul,mul_apply_eq_comp,hu,← map_mul,mul_comm,map_mul,mul_apply_eq_comp,hv]
  exact he.symm

theorem coprime_shift (h : z ≠ w) (k l : ℕ) :
    IsCoprime ((Polynomial.X-C z)^k) ((Polynomial.X-C w)^l) :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow

theorem primary_lost (h : z ≠ w) (ha : a ∈ T.maxGenEigenspace z) (L : ℕ) :
    a ∈ lost T w L := by
  obtain ⟨p,q,hp⟩ := coprime_shift h n L
  have he := congrArg (fun P => aeval T P a) hp
  simp only [map_add,map_mul,map_pow,map_one,LinearMap.add_apply,mul_apply_eq_comp,
    ← shift_eval,one_apply_eq_self] at he
  rw [primary_ker,LinearMap.mem_ker] at ha
  rw [ha,map_zero,zero_add] at he
  rw [← he,← mul_apply_eq_comp,(shift_comm q L T w).eq]
  exact ⟨_,rfl⟩

def factors (s : Finset ℂ) (L : ℕ) := ∏ z ∈ s, (Polynomial.X-C z)^L

theorem in_joint_range {s : Finset ℂ} (ha : ∀ z ∈ s, a ∈ lost T z L) :
    a ∈ LinearMap.range (aeval T (factors s L)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,by simp [factors]⟩
  | @insert z s hz ih =>
    rw [factors,Finset.prod_insert hz]
    refine coprime_range (IsCoprime.prod_right fun w hw =>
      coprime_shift (z := z) (w := w) (fun e => hz (e.symm ▸ hw)) L L) ?_ (ih fun w hw => ha w (Finset.mem_insert_of_mem hw))
    rw [map_pow,← shift_eval]
    exact ha z (Finset.mem_insert_self _ _)


def Enough (T : Op n) (L : ℕ) := (⨆ z : ℂ, LinearMap.ker (shift T z ^ L)) = ⊤

theorem enough_n (T : Op n) : Enough T n := by
  unfold Enough
  simp_rw [← primary_ker]
  exact End.iSup_maxGenEigenspace_eq_top T

theorem enough_one (h : (⨆ z, T.eigenspace z) = ⊤) : Enough T 1 := by
  unfold Enough
  simp only [pow_one]
  simp only [End.eigenspace_def] at h
  exact h

theorem factor_dvd {s : Finset ℂ} (hz : z ∈ s) (L : ℕ) :
    (Polynomial.X - C z)^L ∣ factors s L := Finset.dvd_prod_of_mem _ hz

theorem factors_zero (h : Enough T L) {s : Finset ℂ} (hs : ∀ z ∈ spectrum ℂ T, z ∈ s)
    (a : V n) : aeval T (factors s L) a = 0 := by
  refine Submodule.iSup_induction (fun z => LinearMap.ker (shift T z ^ L))
    (motive := fun a => aeval T (factors s L) a = 0)
    (x := a) (by rw [show _ = ⊤ from h]; trivial) ?_ (map_zero _)
    (fun a b ha hb => by rw [map_add,ha,hb,add_zero])
  intro z v hv
  by_cases he : v = 0
  · rw [he,map_zero]
  obtain ⟨P,hP⟩ := factor_dvd (hs z (primary_spectrum (ker_sub_primary T z L hv) he)) L
  rw [hP,mul_comm,map_mul,map_pow,← shift_eval,mul_apply_eq_comp,
    LinearMap.mem_ker.mp hv,map_zero]

theorem joint_zero (h : Enough T L) (ha : ∀ z ∈ spectrum ℂ T, a ∈ lost T z L) : a = 0 := by
  let s := T.charpoly.roots.toFinset
  have hs (z : ℂ) : z ∈ spectrum ℂ T ↔ z ∈ s := by
    rw [← End.hasEigenvalue_iff_mem_spectrum,End.hasEigenvalue_iff_isRoot_charpoly,
      Multiset.mem_toFinset,mem_roots T.charpoly_monic.ne_zero]
  obtain ⟨b,hb⟩ := in_joint_range (s := s) (fun z hz => ha z ((hs z).mpr hz))
  rw [← hb]
  exact factors_zero h (fun z => (hs z).mp) b

end Primary
end Ensemble

