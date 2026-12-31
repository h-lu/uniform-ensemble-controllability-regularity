module

public import Ens.FibreCont

/-! Conjugate representatives over a real drift. -/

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

scoped instance : StarAddMonoid (V n) where
  star v := WithLp.toLp 2 (fun i => conj (v i))
  star_involutive v := by ext i; exact star_star _
  star_add a b := by ext i; exact star_add (a i) (b i)

@[simp] theorem star_apply (a : V n) (i : Fin n) : star a i = conj (a i) := rfl

scoped instance : NormedStarGroup (V n) where
  norm_star_le a := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp only [star_apply,Complex.norm_conj,le_refl]

scoped instance : StarModule ℂ (V n) where
  star_smul c a := by ext i; exact map_mul (starRingEnd ℂ) c (a i)

scoped instance : StarModule ℝ (V n) where
  star_smul c a := by
    ext i
    change conj ((c:ℂ)*a i) = (c:ℂ)*conj (a i)
    simp

def Fixed (ρ : Prop) (E : Type*) [Star E] (a : E) := ρ → star a = a

def RealDrift (ρ : Prop) (D : C(X,Square n)) :=
  ρ → ∀ x i j, conj (D x i j) = D x i j

variable {ρ : Prop}

theorem cmatrix_real (D : C(X,Mat ℝ n n)) : RealDrift True (cmatrix D) := by
  intro _ x i j
  exact Complex.conj_ofReal _

theorem star_atX (B : Tuple X n m) (x : X) : star (atX B x) = atX (star B) x := rfl

theorem star_op {U : Square n} (h : ∀ i j, conj (U i j) = U i j) (a : V n) :
    star (op U a) = op U (star a) := by
  ext i
  change conj (∑ j, U i j * a j) = ∑ j, U i j * conj (a j)
  simp only [map_sum,map_mul,h]

theorem star_shift {U : Square n} (h : ∀ i j, conj (U i j) = U i j) (z : ℂ) (a : V n) :
    star (shift (op U) z a) = shift (op U) (conj z) (star a) := by
  rw [shift_apply,star_sub,star_op h,star_smul,shift_apply]
  rfl

theorem star_power {U : Square n} (h : ∀ i j, conj (U i j) = U i j) (z : ℂ) (k : ℕ)
    (a : V n) : star ((shift (op U) z ^ k) a) = (shift (op U) (conj z) ^ k) (star a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,star_shift h,ih]

theorem star_lost {U : Square n} (h : ∀ i j, conj (U i j) = U i j)
    (ha : a ∈ lost (op U) z L) : star a ∈ lost (op U) (conj z) L := by
  obtain ⟨b,rfl⟩ := ha
  exact ⟨star b,(star_power h _ _ _).symm⟩

theorem star_mod {U : Square n} (h : ∀ i j, conj (U i j) = U i j)
    (ha : a ≡ b [SMOD lost (op U) z L]) : star a ≡ star b [SMOD lost (op U) (conj z) L] := by
  rw [SModEq.sub_mem,← star_sub]
  exact star_lost h (SModEq.sub_mem.mp ha)

theorem star_combine {U : Square n} (h : ∀ i j, conj (U i j) = U i j)
    (z : ℂ) (B : Block n m) (u : Col L m) :
    star (combine (op U) z B u) = combine (op U) (conj z) (star B) (star u) := by
  simp only [combine,evalJet_apply,star_sum,star_smul,star_power h,Pi.star_apply]

theorem fixed_to_real [CompactSpace X] {B : Tuple X n m} (h : Fixed True _ B) :
    ∃ C : C(X,Mat ℝ n m), column (cmatrix C) = B := by
  let b := fun j => liftProfile Complex.reCLM (B j)
  refine ⟨ofColumns b,?_⟩
  funext j
  rw [← complexProfile_column,column_ofColumns]
  ext x i
  have he : conj (B j x i) = B j x i := congrArg (fun B : Tuple X n m => B j x i) (h trivial)
  change ((B j x i).re : ℂ) = B j x i
  exact Complex.conj_eq_iff_re.mp he

end Primary
end Ensemble

