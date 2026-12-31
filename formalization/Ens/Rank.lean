module

public import Ens.Rows
public import Ens.Complexify

/-! The necessary joint rank test, including the exclusion of infinite fibres. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Module

variable [CompactSpace X]

/-- Evaluate a functional on all columns of the same input. -/
def testInput (B : C(X,Mat K n m)) : (C(X,Vec K n) →L[K] K) →ₗ[K] (Fin m → K) where
  toFun ℓ j := ℓ (column B j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eigen_pow {D : C(X,Mat K n n)} {z : K} {ℓ : (C(X,Vec K n) →L[K] K)}
    (he : ∀ f, ℓ (act D f) = z * ℓ f) (k : ℕ) (f : C(X,Vec K n)) :
    ℓ (act (D^k) f) = z^k * ℓ f := by
  induction k with
  | zero => rw [pow_zero, act_one, pow_zero, one_mul]
  | succ k ih => rw [pow_succ', act_mul, he, ih, pow_succ', mul_assoc]

theorem eigen_ext {D : C(X,Mat K n n)} {B : C(X,Mat K n m)} {z : K}
    (h : Controllable D B) {ℓ p : (C(X,Vec K n) →L[K] K)}
    (hℓ : ∀ f, ℓ (act D f) = z * ℓ f) (hp : ∀ f, p (act D f) = z * p f)
    (he : testInput B ℓ = testInput B p) : ℓ = p := by
  have hd := (controllable_iff_dense D B).mp h
  rw [krylov_eq_column] at hd
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨k,j,rfl⟩
  have hj : ℓ (column B j) = p (column B j) := congrFun he j
  rw [eigen_pow hℓ, eigen_pow hp, hj]

variable (ι : K →+* ℂ) (A : C(X, Mat K n n))

/-- Joint rank at one value as in Definition 2.2. -/
def JointAt (B : C(X,Mat ℂ n m)) (z : ℂ) :=
  (fiber ι A z).Finite ∧ InjOn (testInput B) (leftRows ι A z)

theorem jointAt_bound {B : C(X,Mat ℂ n m)} {z : ℂ} (hj : JointAt ι A B z) :
    multiplicity ι A z ≤ m := by
  obtain ⟨h,hin⟩ := hj
  rw [leftRows_eq_range ι A z h] at hin
  let L := (testInput B).comp (rowSum ι A z h.toFinset)
  have hinj : Function.Injective L := by
    intro a b he
    exact rowSum_injective ι A z _ (hin ⟨a,rfl⟩ ⟨b,rfl⟩ he)
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  rw [rowFamily_finrank, finrank_pi, Fintype.card_fin] at hd
  rw [multiplicity, dite_eq_left h, ← Nat.cast_sum]
  exact ENat.natCast_le_natCast.mpr hd

section
variable {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
  (hD : ∀ x, D x = (A x).map ι)
  (h : Controllable D B)
include h hD

theorem sample_sum_le (z : ℂ) (s : Finset X) :
    ∑ x ∈ s, finrank ℂ ((operator ι A x).eigenspace z) ≤ m := by
  let L := (testInput B).comp (rowSum ι A z s)
  have hinj : Function.Injective L := by
    intro a b he
    apply rowSum_injective ι A z s
    exact eigen_ext h (rowSum_eigen ι A z s hD a) (rowSum_eigen ι A z s hD b) he
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [rowFamily_finrank, finrank_pi, Fintype.card_fin] at hd

theorem finite_fiber_of_controllable (z : ℂ) : (fiber ι A z).Finite := by
  by_contra hinf
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (m+1)
  have hh := Finset.card_nsmul_le_sum s (fun x => finrank ℂ ((operator ι A x).eigenspace z))
    1 (fun x hx => eigen_dim_pos ι A (hs hx))
  rw [smul_eq_mul, mul_one, hc] at hh
  exact (Nat.not_succ_le_self m) (hh.trans (sample_sum_le ι A hD h z s))

theorem joint_of_controllable (z : ℂ) : JointAt ι A B z := by
  refine ⟨finite_fiber_of_controllable ι A hD h z, ?_⟩
  intro ℓ hℓ p hp he
  exact eigen_ext h (leftRows_eigen ι A z hD hℓ) (leftRows_eigen ι A z hD hp) he

theorem maxMultiplicity_le_of_controllable : maxMultiplicity ι A ≤ m :=
  iSup₂_le fun z _ => jointAt_bound ι A (joint_of_controllable ι A hD h z)

end

theorem maxMultiplicity_le_minInputs
    (complexify : ∀ {l}, ∀ B : C(X,Mat K n l), Controllable A B →
      ∃ D : C(X, Mat ℂ n n), (∀ x, D x = (A x).map ι) ∧
        ∃ U : C(X,Mat ℂ n l), Controllable D U) :
    maxMultiplicity ι A ≤ minInputs A := by
  by_cases ht : minInputs A = ⊤
  · rw [ht]; exact le_top
  obtain ⟨l,_,he,U,hU⟩ := minInputs_attained A (lt_top_iff_ne_top.mpr ht)
  obtain ⟨D,hD,V,hV⟩ := complexify U hU
  rw [he]
  exact maxMultiplicity_le_of_controllable ι A hD hV

theorem realSpectrumRank_of_minInputs (A : C(X,Mat ℝ n n)) (hm : 0 < m)
    (h : minInputs A ≤ m) : RealSpectrumRank Complex.ofRealHom A m := by
  obtain ⟨B,hB⟩ := (minInputs_le_iff A hm).mp h
  refine ⟨B,column (cmatrix B), fun j x i => ?_, fun z _ _ => ?_⟩
  · simp
  · exact joint_of_controllable Complex.ofRealHom A (fun x => cmatrix_apply A x)
      ((controllable_cmatrix_iff A B).mpr hB) z

theorem lower_real (A : C(X,Mat ℝ n n)) :
    maxMultiplicity Complex.ofRealHom A ≤ minInputs A :=
  maxMultiplicity_le_minInputs _ _ fun B hB =>
    ⟨cmatrix A,cmatrix_apply A,cmatrix B,(controllable_cmatrix_iff A B).mpr hB⟩

theorem lower_complex (A : C(X,Mat ℂ n n)) :
    maxMultiplicity (RingHom.id ℂ) A ≤ minInputs A :=
  maxMultiplicity_le_minInputs _ _ fun B hB => ⟨A,fun _ => rfl,B,hB⟩

end Ensemble

