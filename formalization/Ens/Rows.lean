module

public import Ens.Column
public import Mathlib.Topology.UrysohnsLemma

/-! Bilinear left eigenrows and the dimension of the joint test in (1.4). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Module

theorem rank_eq_finrank (D : Mat K n m) :
    D.rank = finrank K (LinearMap.range (Matrix.toEuclideanLin D)) :=
  D.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ _).toBasis
    (EuclideanSpace.basisFun _ _).toBasis

theorem rank_shift (D : Mat ℂ n n) (z : ℂ) :
    (D - z • (1 : Mat ℂ n n)).rank +
      finrank ℂ (Module.End.eigenspace (Matrix.toEuclideanLin D) z) = n := by
  rw [rank_eq_finrank, map_sub, map_smul, Module.End.eigenspace_def]
  have h : Matrix.toEuclideanLin (1 : Mat ℂ n n) = 1 := Matrix.toLpLin_one 2
  rw [h, LinearMap.finrank_range_add_finrank_ker, finrank_euclideanSpace_fin]

/-- The transpose eigenspace. No conjugation enters this pairing. -/
def rowSpace (D : Mat ℂ n n) (z : ℂ) : Submodule ℂ (Vec ℂ n) :=
  Module.End.eigenspace (Matrix.toEuclideanLin Dᵀ) z

theorem rowSpace_finrank (D : Mat ℂ n n) (z : ℂ) :
    finrank ℂ (rowSpace D z) = finrank ℂ (Module.End.eigenspace (Matrix.toEuclideanLin D) z) := by
  have h := rank_shift Dᵀ z
  rw [← Matrix.transpose_one (n := Fin n) (α := ℂ), ← Matrix.transpose_smul,
    ← Matrix.transpose_sub, Matrix.rank_transpose] at h
  exact Nat.add_left_cancel (h.trans (rank_shift D z).symm)

theorem mem_rowSpace {D : Mat ℂ n n} {z : ℂ} {v : Vec ℂ n} :
    v ∈ rowSpace D z ↔ v.ofLp ᵥ* D = z • v.ofLp := by
  rw [rowSpace, Module.End.mem_eigenspace_iff, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_transpose]
  exact ⟨congrArg WithLp.ofLp, congrArg (WithLp.toLp 2)⟩

/-- Any row is evaluated by the bilinear matrix dot product. -/
def pairRow (b : Vec ℂ n) : Vec ℂ n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => b.ofLp ⬝ᵥ v.ofLp
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun c _ => dotProduct_smul c _ _ }

@[simp] theorem pairRow_apply (b v : Vec ℂ n) : pairRow b v = b.ofLp ⬝ᵥ v.ofLp := rfl

theorem pairRow_eigen {D : Mat ℂ n n} {z : ℂ} {b : Vec ℂ n} (hb : b ∈ rowSpace D z)
    (v : Vec ℂ n) : pairRow b (Matrix.toEuclideanLin D v) = z * pairRow b v := by
  change b.ofLp ⬝ᵥ D *ᵥ v.ofLp = _
  rw [Matrix.dotProduct_mulVec, mem_rowSpace.mp hb, smul_dotProduct]
  rfl

variable (ι : K →+* ℂ) (A : C(X, Mat K n n)) (z : ℂ) (s : Finset X)

/-- Finite sums of left eigenrows, retaining the points as separate coordinates. -/
abbrev RowFamily := (x : s) → rowSpace ((A x).map ι) z

theorem rowFamily_finrank :
    finrank ℂ (RowFamily ι A z s) =
      ∑ x ∈ s, finrank ℂ ((operator ι A x).eigenspace z) := by
  rw [finrank_pi_fintype, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun x _ => rowSpace_finrank ((A x).map ι) z

variable [CompactSpace X]

/-- Send a family to its functional on the whole space of profiles. -/
def rowSum : RowFamily ι A z s →ₗ[ℂ] ProfileDual X n where
  toFun b := ∑ x : s, (pairRow (b x)).comp (ContinuousMap.evalCLM ℂ (x : X))
  map_add' b c := by
    ext f
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      add_apply, pairRow_apply, Pi.add_apply, Submodule.coe_add]
    exact (Finset.sum_congr rfl fun x _ => add_dotProduct _ _ _).trans
      (Finset.sum_add_distrib)
  map_smul' r b := by
    ext f
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, pairRow_apply, Pi.smul_apply, Submodule.coe_smul,
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_dotProduct r _ _

@[simp] theorem rowSum_apply (b : RowFamily ι A z s) (f : C(X,Vec ℂ n)) :
    rowSum ι A z s b f = ∑ x : s, (b x).val.ofLp ⬝ᵥ (f x).ofLp := by
  simp [rowSum]

omit [CompactSpace X] in
/-- Continuous interpolation of a single nonzero value on a finite set. -/
theorem supported_at (x : s) (v : Vec K n) :
    ∃ f : C(X, Vec K n), f x = v ∧ ∀ y : s, y ≠ x → f y = 0 := by
  obtain ⟨g,hg0,hg1,_⟩ := exists_continuous_zero_one_of_isClosed (s.erase (x : X)).finite_toSet.isClosed
    (isClosed_singleton (x := (x : X))) (by simp)
  refine ⟨⟨fun t => g t • v, g.continuous.smul continuous_const⟩, ?_, fun y hy => ?_⟩
  · change g x • v = v
    have h : g x = 1 := hg1 (mem_singleton _)
    rw [h, one_smul]
  · change g y • v = 0
    have h : g y = 0 := hg0 (Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.property⟩)
    rw [h, zero_smul]

theorem rowSum_injective : Function.Injective (rowSum ι A z s) := by
  intro b c h
  funext x
  apply Subtype.ext
  ext i
  obtain ⟨f,hf,hf0⟩ := supported_at s x (EuclideanSpace.single i (1:ℂ))
  have aux (a : RowFamily ι A z s) : rowSum ι A z s a f = (a x).val i := by
    rw [rowSum_apply, Finset.sum_eq_single x, hf]
    · exact dotProduct_single_one _ _
    · intro y _ hne
      rw [hf0 _ hne]
      exact dotProduct_zero _
    · simp
  rw [← aux b, ← aux c, h]


theorem leftRows_eq_range (h : (fiber ι A z).Finite) :
    leftRows ι A z = LinearMap.range (rowSum ι A z h.toFinset) := by
  ext ℓ
  constructor
  · rintro ⟨h',b,hb,he⟩
    let a : RowFamily ι A z h.toFinset := fun x =>
      ⟨WithLp.toLp 2 (b x), mem_rowSpace.mpr (hb x (h.mem_toFinset.mp x.property))⟩
    refine ⟨a, ?_⟩
    ext f
    rw [he, ← Finset.sum_coe_sort h'.toFinset, rowSum_apply]
  · rintro ⟨a,rfl⟩
    let b : X → Fin n → ℂ := fun x =>
      if hx : x ∈ h.toFinset then (a ⟨x,hx⟩).val.ofLp else 0
    refine ⟨h,b,fun x hx => ?_,fun f => ?_⟩
    · simp only [b, h.mem_toFinset.mpr hx, dite_true]
      exact mem_rowSpace.mp (a ⟨x,h.mem_toFinset.mpr hx⟩).property
    · rw [rowSum_apply, ← Finset.sum_coe_sort h.toFinset]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [b, h.mem_toFinset.mp x.property]

/-- For finite fibres this is the subspace in (1.4). -/
def rowSubspace (h : (fiber ι A z).Finite) := LinearMap.range (rowSum ι A z h.toFinset)

theorem rowSubspace_dim (h : (fiber ι A z).Finite) :
    (finrank ℂ (rowSubspace ι A z h) : ℕ∞) = multiplicity ι A z := by
  unfold rowSubspace
  rw [LinearMap.finrank_range_of_inj (rowSum_injective ι A z h.toFinset), rowFamily_finrank,
    multiplicity, dite_eq_left h, Nat.cast_sum]

theorem rowSum_eigen {D : C(X, Mat ℂ n n)} (hD : ∀ x, D x = (A x).map ι)
    (a : RowFamily ι A z s) (f : C(X,Vec ℂ n)) :
    rowSum ι A z s a (act D f) = z * rowSum ι A z s a f := by
  rw [rowSum_apply, rowSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [act_apply, hD]
  exact pairRow_eigen (a x).property _

theorem leftRows_eigen {D : C(X, Mat ℂ n n)} (hD : ∀ x, D x = (A x).map ι)
    {ℓ : ProfileDual X n} (hℓ : ℓ ∈ leftRows ι A z) (f : C(X,Vec ℂ n)) :
    ℓ (act D f) = z * ℓ f := by
  have h : (fiber ι A z).Finite := Exists.fst hℓ
  rw [leftRows_eq_range ι A z h] at hℓ
  obtain ⟨a,rfl⟩ := hℓ
  exact rowSum_eigen ι A z h.toFinset hD a f

end Ensemble

