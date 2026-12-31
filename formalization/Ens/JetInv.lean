module

public import Ens.SurjJet

/-! A continuous inverse chart when one leading coordinate is nonzero. -/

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

variable {Γ Λ : Set (X × ℂ)} {ρ : Prop} {x : X} {M : ℝ}

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

variable {u v : Col L m} {c : Jet L} {i : Fin m}

variable [NeZero L]

theorem jet_const_zero (a : ℂ) : jet L (C a) 0 = Pi.single 0 a := by
  ext i
  by_cases h : i = 0
  · subst i; simp [jet]
  have he : i.val ≠ 0 := fun e => h (Fin.ext e)
  simp [jet,coeff_C,h,he]

theorem jet_one_eq : jet L 1 0 = Pi.single 0 1 := by
  simpa using jet_const_zero (L := L) 1

def polyInv (P : Polynomial ℂ) (a : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | k+1 => C a + (1 - P * C a) * polyInv P a k

def invIt (c : Jet L) : ℕ → Jet L
  | 0 => 0
  | k+1 =>
    let b := Pi.single 0 (c 0)⁻¹
    b + Trunc.prod (jet L 1 0 - Trunc.prod c b) (invIt c k)

def invJ (c : Jet L) := invIt c L

omit [NeZero L] in
theorem polyInv_sub (P : Polynomial ℂ) (a : ℂ) (k) :
    1 - P * polyInv P a k = (1 - P * C a)^k := by
  induction k with
  | zero => simp [polyInv]
  | succ k ih =>
    rw [polyInv,pow_succ',← ih]
    ring

theorem jet_invIt (P : Polynomial ℂ) (k) :
    jet L (polyInv P (P.eval 0)⁻¹ k) 0 = invIt (jet L P 0) k := by
  induction k with
  | zero => simp [polyInv,invIt]
  | succ k ih =>
    simp only [polyInv,jet_add,jet_mul,jet_sub,jet_const_zero,ih,invIt]
    rw [show jet L P 0 0 = P.eval 0 by simp [jet_pd,pd]]

theorem prod_invJ (hc : c 0 ≠ 0) : Trunc.prod c (invJ c) = Pi.single 0 1 := by
  obtain ⟨P,rfl⟩ := jet_surj 0 c
  have h0 : P.eval 0 ≠ 0 := by simpa [jet_pd,pd] using hc
  have h : Polynomial.X ∣ 1 - P * C (P.eval 0)⁻¹ := by
    simpa [dvd_iff_isRoot,IsRoot.def,h0] using
      (show Polynomial.X - C (0:ℂ) ∣ 1 - P * C (P.eval 0)⁻¹ by
        rw [dvd_iff_isRoot]; simp [IsRoot.def,h0])
  have hd : Polynomial.X ^ L ∣ 1-P * polyInv P (P.eval 0)⁻¹ L := by
    rw [polyInv_sub]
    exact pow_dvd_pow_of_dvd h L
  rw [invJ,← jet_invIt,← jet_mul,← jet_one_eq]
  ext i
  exact (sub_eq_zero.mp (by simpa [jet] using
    (X_pow_dvd_iff.mp hd i.val i.isLt))).symm

theorem invJ_cont : ContinuousOn (invJ (L := L)) {c | c 0 ≠ 0} := by
  have hb : ContinuousOn (fun c : Jet L => (Pi.single 0 (c 0)⁻¹ : Jet L)) {c | c 0 ≠ 0} := by
    apply continuousOn_pi.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [Pi.single_eq_same]
      exact (continuous_apply _).continuousOn.inv₀ (fun _ h => h)
    simp only [Pi.single_eq_of_ne hi]
    exact continuousOn_const
  unfold invJ
  suffices ha : ∀ k, ContinuousOn (fun c : Jet L => invIt c k) {c | c 0 ≠ 0} from ha L
  intro k
  induction k with
  | zero => simp only [invIt]; exact continuousOn_const
  | succ k ih =>
    simp only [invIt]
    apply hb.add
    refine prod_cont.comp_continuousOn (ContinuousOn.prodMk (continuousOn_const.sub ?_) ih)
    exact prod_cont.comp_continuousOn (continuousOn_id.prodMk hb)


def repair (D : C(X,Square n)) (z : ℂ) (i : Fin m) (B : Tuple X n m)
    (u : Col L m) (g : C(X,V n)) : Tuple X n m :=
  B - Pi.single i (scaleJ D z (invJ (u i)) (appJ D z B u - g))

omit [CompactSpace X] in
theorem repair_self (D : C(X,Square n)) (z) (i : Fin m) (B : Tuple X n m) (u : Col L m) :
    repair D z i B u (appJ D z B u) = B := by
  simp [repair]

omit [CompactSpace X] in
theorem repaired (hi : lead u i ≠ 0) (hg : g ∈ slice D Γ z L) (B : Tuple X n m) :
    appJ D z (repair D z i B u g) u ∈ slice D Γ z L := by
  rw [repair,appJ_diff,appJ_single,← SModEq.sub_mem]
  have e := scaleJ_prod D Γ z (u i) (invJ (u i)) (appJ D z B u - g)
  rw [prod_invJ hi,scaleJ_one] at e
  refine SModEq.trans ?_ e
  rw [SModEq.sub_mem,sub_sub_cancel]
  exact hg

theorem repair_cont {Y : Type*} [TopologicalSpace Y] {U : Y → Col L m} {g : Y → C(X,V n)}
    {A : Y → Tuple X n m} {p : Y → ℂ} {s : Set Y} (D : C(X,Square n)) (hp : ContinuousOn p s)
    (hA : ContinuousOn A s) (hu : ContinuousOn U s) (hg : ContinuousOn g s)
    (hi : ∀ y ∈ s, lead (U y) i ≠ 0) :
    ContinuousOn (fun y => repair D (p y) i (A y) (U y) (g y)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hv := hu.domRestrict
  have he : Continuous (fun y : s => invJ (U y i)) :=
    invJ_cont.comp_continuous ((continuous_apply i).comp hv) (fun y => hi y y.property)
  have hc : Continuous (fun f : C(X,V n) => (Pi.single i f : Tuple X n m)) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simp; exact continuous_id
    simp only [Pi.single_eq_of_ne hj]
    exact continuous_const
  exact hA.domRestrict.sub (hc.comp
    (scaleJ_cont D hp.domRestrict he ((appJ_cont D hp.domRestrict hA.domRestrict hv).sub
      hg.domRestrict)))

end Primary
end Ensemble
