module

public import Ens.HolExclude
public import Ens.Pivot

/-! Antiholomorphic jet stacks, their real regularity and their action on polynomial columns. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {d m j s l : ℕ} {U V : Set ℂ} {z : ℂ}

abbrev RowField (d m : ℕ) := Fin d → Fin m → ℂ → ℂ
variable {F : RowField d m}

def SmoothRows (s : ℕ) (F : RowField d m) (U : Set ℂ) : Prop :=
  ∀ i b, ContDiffOn ℝ s (F i b) U

def rowProduct (F : RowField d m) (P : ℂ → Col m) (i : Fin d) (z : ℂ) : ℂ :=
  ∑ b, F i b z * P z b

def polyCol (p : Fin m → Polynomial ℂ) (z : ℂ) : Col m := fun b => (p b).eval z

theorem polyCol_holo (p : Fin m → Polynomial ℂ) : Differentiable ℂ (polyCol p) :=
  differentiable_pi.mpr (fun i => (p i).differentiable)

theorem smooth_product (ho : IsOpen U) (hf : SmoothRows s F U) {P : ℂ → Col m}
    (hp : DifferentiableOn ℂ P U) (i : Fin d) :
    ContDiffOn ℝ s (rowProduct F P i) U := by
  have h : ContDiffOn ℝ s P U := (hp.contDiffOn ho).restrict_scalars ℝ
  exact ContDiffOn.sum fun b _ => (hf i b).mul (contDiffOn_pi.mp h b)

/-- Matrix action on a coefficient vector with the ordinary product norm. -/
def rowOperator {I : Type} [Fintype I] (m : ℕ) :
    (I → Col m) →L[ℂ] Col m →L[ℂ] (I → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.pi fun i =>
        ∑ b, A i b • ContinuousLinearMap.proj b
      map_add' := by
        intro A B
        ext x i
        simp only [ContinuousLinearMap.pi_apply,Pi.add_apply,add_apply,sum_apply,smul_apply,smul_eq_mul,
          add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro a A
        ext x i
        simp only [ContinuousLinearMap.pi_apply,Pi.smul_apply,smul_apply,RingHom.id_apply,
          sum_apply,Finset.mul_sum,mul_assoc,smul_eq_mul] }

theorem rowOperator_apply {I : Type} [Fintype I] (A : I → Col m) (x : Col m) (i : I) :
    rowOperator m A x i = ∑ b, A i b * x b := by
  change (∑ b, A i b • (ContinuousLinearMap.proj b : Col m →L[ℂ] ℂ)) x = _
  simp only [sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

def stackRows (F : RowField d m) (j : ℕ) (z : ℂ) (t : StackIndex d j) : Col m :=
  fun b => dbJ t.1.val (F t.2 b) z

def stack (F : RowField d m) (j : ℕ) (z : ℂ) : Col m →L[ℂ] StackSpace d j :=
  rowOperator m (stackRows F j z)

theorem stack_apply (F : RowField d m) (j : ℕ) (z : ℂ) (p : Col m) (t : StackIndex d j) :
    stack F j z p t = ∑ b, dbJ t.1.val (F t.2 b) z * p b :=
  rowOperator_apply _ _ _

theorem stack_smooth (ho : IsOpen U) (hf : SmoothRows s F U) (hj : l+j ≤ s) :
    ContDiffOn ℝ l (stack F j) U := by
  have h : ContDiffOn ℝ l (stackRows F j) U := by
    refine contDiffOn_pi.mpr fun t => contDiffOn_pi.mpr fun b => ?_
    exact dbJ_smooth ho (hf t.2 b) (j := t.1.val) (by have := t.1.isLt; omega)
  exact ((rowOperator (I := StackIndex d j) m).restrictScalars ℝ).contDiff.comp_contDiffOn h

theorem stack_continuous (ho : IsOpen U) (hf : SmoothRows s F U) (hj : j ≤ s) :
    ContinuousOn (stack F j) U :=
  (stack_smooth (l := 0) ho hf (j := j) (by omega)).continuousOn

theorem stack_product (ho : IsOpen U) (hf : SmoothRows s F U) (hj : j ≤ s)
    {P : ℂ → Col m} (hp : DifferentiableOn ℂ P U) :
    RepresentsJets (stack F j) U P (rowProduct F P) := by
  intro z hz t
  have hh : t.1.val ≤ s := (Nat.le_of_lt_succ t.1.isLt).trans hj
  have h : ContDiffOn ℝ s P U := (hp.contDiffOn ho).restrict_scalars ℝ
  unfold rowProduct
  rw [stack_apply,dbJ_sum ho (v := fun b w => F t.2 b w * P w b)
    (fun b _ => (hf _ b).mul (contDiffOn_pi.mp h b)) hh hz]
  exact Finset.sum_congr rfl fun b _ =>
    dbJ_mul_holo ho (hf _ b) (differentiableOn_pi.mp hp b) hh hz


def stackKer (F : RowField d m) (j : ℕ) (z : ℂ) : Submodule ℂ (Col m) :=
  LinearMap.ker (stack F j z).toLinearMap

theorem stackKer_antitone (F : RowField d m) (z : ℂ) (h : j ≤ l) :
    stackKer F l z ≤ stackKer F j z := by
  intro v hv
  change stack F l z v = 0 at hv
  change stack F j z v = 0
  exact funext fun t => congrFun hv (Fin.castLE (Nat.succ_le_succ h) t.1,t.2)

theorem stack_rank_nullity (F : RowField d m) (j : ℕ) (z : ℂ) :
    cRank (stack F j z) + finrank ℂ (stackKer F j z) = m :=
  (stack F j z).toLinearMap.finrank_range_add_finrank_ker.trans (finrank_col _)

theorem stack_rank_mono (F : RowField d m) (z : ℂ) :
    Monotone (fun j => cRank (stack F j z)) := by
  intro j l h
  have := stack_rank_nullity F j z
  have := stack_rank_nullity F l z
  have := Submodule.finrank_mono (stackKer_antitone F z h)
  dsimp
  omega

theorem stack_succ_ker (h : cRank (stack F j z) = cRank (stack F (j+1) z))
    {v : Col m} (hv : stack F j z v = 0) : stack F (j+1) z v = 0 := by
  have he : stackKer F (j+1) z = stackKer F j z := by
    refine Submodule.eq_of_le_of_finrank_le (stackKer_antitone _ _ (Nat.le_succ j)) ?_
    have := stack_rank_nullity F j z
    have := stack_rank_nullity F (j+1) z
    omega
  change v ∈ stackKer F (j+1) z
  rw [he]
  exact hv

theorem stack_injective (h : m ≤ cRank (stack F j z)) :
    Function.Injective (stack F j z) := by
  change Function.Injective (stack F j z).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp
    (show finrank ℂ (stackKer F j z) = 0 by have := stack_rank_nullity F j z; omega)

end Ensemble

