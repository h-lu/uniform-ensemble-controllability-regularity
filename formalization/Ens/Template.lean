module

public import Ens.SharedRow
public import Ens.InputRank

/-! Affine spectral models, left coordinates, and simplicity of the full spectrum. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

theorem simple_roots_of_eigen (D : Module.End ℂ (Vec ℂ n)) (z : Fin n → ℂ)
    (hz : Function.Injective z) (hl : ∀ i, (z i).re < 0)
    (r : Fin n → Vec ℂ n →L[ℂ] ℂ)
    (hr : ∀ i, r i (WithLp.toLp 2 (fun _ => (1:ℂ))) = 1)
    (he : ∀ i v, r i (D v) = z i * r i v) :
    ∀ w ∈ spectrum ℂ D, D.charpoly.rootMultiplicity w = 1 ∧ w.re < 0 := by
  let F := Finset.univ.image z
  have hroot (w : ℂ) : w ∈ spectrum ℂ D ↔ w ∈ D.charpoly.roots := by
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum,Module.End.hasEigenvalue_iff_isRoot_charpoly,
      mem_roots D.charpoly_monic.ne_zero]
  have hm (i) : z i ∈ spectrum ℂ D := by
    intro hu
    obtain ⟨v,hv⟩ := ((Module.End.isUnit_iff _).mp hu).2
      (WithLp.toLp 2 (fun _ => (1:ℂ)))
    have h1 := (congrArg (r i) hv).trans (hr i)
    change r i (z i • v - D v) = 1 at h1
    simp [he] at h1
  have hle : F.val ≤ D.charpoly.roots := by
    apply (Multiset.le_iff_subset F.nodup).mpr
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show w ∈ F from hw)
    exact (hroot _).mp (hm i)
  have hEq : F.val = D.charpoly.roots :=
    Multiset.eq_of_le_of_card_le hle (D.charpoly.card_roots'.trans_eq (by
      rw [D.charpoly_natDegree,finrank_euclideanSpace_fin]
      change n = F.card
      simp [F,Finset.card_image_of_injective _ hz]))
  intro w hw
  have h : w ∈ F.val := hEq.symm ▸ (hroot w).mp hw
  refine ⟨by rw [← count_roots,← hEq]; exact Multiset.count_eq_one_of_mem F.nodup h,?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show w ∈ F from h)
  exact hl i

def intoC {ι : K →+* ℂ} (h : Continuous ι) (A : C(X,Mat K n m)) :
    C(X,Mat ℂ n m) :=
  ⟨fun x => (A x).map ι,continuous_matrix fun i j => h.comp (A.continuous.matrix_elem i j)⟩

structure Transfer (ι : K →+* ℂ) : Prop where
  cont : Continuous ι
  real : ∀ t : ℝ, ι (t • (1:K)) = t
  down : ∀ {Y : Type} [MetricSpace Y] [CompactSpace Y] {n m : ℕ}
    (A : C(Y, Mat K n n)) (B : C(Y, Mat K n m)),
    Controllable (intoC cont A) (intoC cont B) → Controllable A B

theorem real_transfer : Transfer Complex.ofRealHom := by
  refine ⟨Complex.continuous_ofReal,fun t => by simp,?_⟩
  intro Y _ _ n m A B
  exact (controllable_cmatrix_iff A B).mp

theorem complex_transfer : Transfer (RingHom.id ℂ) := by
  refine ⟨continuous_id,fun t => by simp [Complex.real_smul],?_⟩
  intro Y _ _ n m A B h
  exact h

structure Template (ι : K →+* ℂ) (S : Set (Vec ℝ 2)) (n : ℕ) where
  lin : Vec ℝ 2 →ₗ[ℝ] Mat K n n
  off : Mat K n n
  height : Vec ℝ 2 → ℝ
  smooth : ContDiff ℝ ∞ height
  normal : ∀ x : S, (lin x + off)ᴴ * (lin x + off) = (lin x + off) * (lin x + off)ᴴ
  r : Fin n → Vec ℂ n →L[ℂ] ℂ
  joint : Joint r
  unit : ∀ i, r i (WithLp.toLp 2 (fun _ => (1:ℂ))) = 1
  z : Fin n → S → ℂ
  sep : Separated z
  left : ∀ i x, (z i x).re < 0
  action : ∀ i (x : S) v, r i (Matrix.toEuclideanLin ((lin x + off).map ι) v) = z i x * r i v
  images : Imaging z (fun x => height x.val)

variable {ι : K →+* ℂ}
namespace Template
variable (D : Template ι S n)

def ambient (x : Vec ℝ 2) := D.lin x + D.off

theorem ambient_smooth : ContDiff ℝ ∞ D.ambient :=
  D.lin.toContinuousLinearMap.contDiff.add contDiff_const

def drift : C(S,Mat K n n) :=
  ⟨S.domRestrict D.ambient,D.ambient_smooth.continuous.comp continuous_subtype_val⟩

theorem simple (x : S) :
    ∀ z ∈ spectrum ℂ (operator ι D.drift x),
      (operator ι D.drift x).charpoly.rootMultiplicity z = 1 ∧ z.re < 0 :=
  simple_roots_of_eigen _ _ (D.sep.injective x) (fun i => D.left i x)
    D.r D.unit (fun i v => D.action i x v)

end Template
end Ensemble

