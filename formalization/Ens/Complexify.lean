module

public import Ens.Column

/-! Complexification of the uniform control criterion for real data. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable {F : Type} [RCLike F]

/-- A continuous scalar operation applied independently to each coordinate. -/
def liftScalar (L : K →L[ℝ] F) : Vec K n →L[ℝ] Vec F n where
  toFun v := WithLp.toLp 2 (fun i => L (v i))
  map_add' _ _ := by ext i; exact map_add L _ _
  map_smul' c _ := by ext i; exact map_smul L c _
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => L.continuous.comp (PiLp.continuous_apply 2 _ i))

variable [CompactSpace X]

def liftProfile (L : K →L[ℝ] F) : C(X,Vec K n) →L[ℝ] C(X,Vec F n) where
  toFun f := ⟨fun x => liftScalar L (f x), (liftScalar L).continuous.comp f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ => map_add (liftScalar L) _ _
  map_smul' c _ := ContinuousMap.ext fun _ => map_smul (liftScalar L) c _
  cont := ContinuousMap.continuous_of_continuous_uncurry _ <|
    (liftScalar L).continuous.comp (continuous_fst.eval continuous_snd)

abbrev complexProfile : C(X,Vec ℝ n) →L[ℝ] C(X,Vec ℂ n) := liftProfile Complex.ofRealCLM

theorem complexProfile_re_im (f : C(X, Vec ℂ n)) :
    complexProfile (liftProfile Complex.reCLM f) +
      Complex.I • complexProfile (liftProfile Complex.imCLM f) = f := by
  ext x i
  change (↑(f x i).re : ℂ) + Complex.I * ↑(f x i).im = _
  rw [mul_comm, Complex.re_add_im]

theorem lift_complexProfile (L : ℂ →L[ℝ] ℝ) (f : C(X,Vec ℝ n)) :
    liftProfile L (complexProfile f) = L 1 • f := by
  ext x i
  change L (↑(f x i) : ℂ) = L 1 * f x i
  simpa [Complex.real_smul, mul_comm] using map_smul L (f x i) 1

/-- Entrywise canonical complexification. -/
def cmatrix (D : C(X, Mat ℝ n m)) : C(X, Mat ℂ n m) :=
  ⟨fun x => (D x).map Complex.ofRealHom, continuous_matrix fun i j =>
    Complex.continuous_ofReal.comp (D.continuous.matrix_elem i j)⟩

omit [CompactSpace X] in
@[simp] theorem cmatrix_apply (D : C(X, Mat ℝ n m)) (x : X) :
    cmatrix D x = (D x).map Complex.ofRealHom := rfl

variable (A : C(X, Mat ℝ n n)) (B : C(X, Mat ℝ n m))

theorem complexProfile_act (f : C(X,Vec ℝ m)) :
    complexProfile (act B f) = act (cmatrix B) (complexProfile f) := by
  ext x i
  exact Complex.ofRealHom.map_mulVec (B x) (f x).ofLp i

omit [CompactSpace X] in
theorem cmatrix_pow (k : ℕ) : cmatrix (A^k) = cmatrix A ^ k := by
  ext x : 1
  simp only [cmatrix_apply, ContinuousMap.pow_apply, Matrix.map_pow]

theorem complexProfile_column (j : Fin m) :
    complexProfile (column B j) = column (cmatrix B) j := by
  ext x i
  change (↑(column B j x i) : ℂ) = _
  simp

theorem complexProfile_column_pow (k : ℕ) (j : Fin m) :
    complexProfile (act (A^k) (column B j)) = act (cmatrix A ^ k) (column (cmatrix B) j) := by
  rw [complexProfile_act, cmatrix_pow, complexProfile_column]

theorem complexProfile_mem_krylov {f : C(X,Vec ℝ n)} (hf : f ∈ krylov A B) :
    complexProfile f ∈ krylov (cmatrix A) (cmatrix B) := by
  rw [krylov_eq_column] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,j,rfl⟩ := h
    rw [complexProfile_column_pow]
    exact (krylov_le_iff_column _ _).mp le_rfl k j
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h

theorem liftProfile_mem_krylov {f : C(X,Vec ℂ n)} (hf : f ∈ krylov (cmatrix A) (cmatrix B)) :
    ∀ L : ℂ →L[ℝ] ℝ, liftProfile L f ∈ krylov A B := by
  rw [krylov_eq_column] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,j,rfl⟩ := h
    intro L
    rw [← complexProfile_column_pow, lift_complexProfile]
    exact Submodule.smul_mem _ _ ((krylov_le_iff_column A B).mp le_rfl k j)
  | zero => intro L; rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g => intro L; rw [map_add]; exact Submodule.add_mem _ (h L) (g L)
  | smul c _ _ h =>
    intro L
    exact h (L.comp (c • ContinuousLinearMap.id ℝ ℂ))

theorem controllable_cmatrix_iff : Controllable (cmatrix A) (cmatrix B) ↔ Controllable A B := by
  rw [controllable_iff_dense, controllable_iff_dense]
  constructor
  · intro h f
    have ht := (liftProfile (X := X) (n := n) Complex.reCLM).continuous
    have hi := image_closure_subset_closure_image ht (mem_image_of_mem _ (h (complexProfile f)))
    rw [lift_complexProfile, Complex.reCLM_apply, Complex.one_re, one_smul] at hi
    refine closure_mono ?_ hi
    rintro _ ⟨g,hg,rfl⟩
    exact liftProfile_mem_krylov A B hg _
  · intro h f
    have hm (g : C(X,Vec ℝ n)) :
        complexProfile g ∈ (krylov (cmatrix A) (cmatrix B)).topologicalClosure := by
      have hi := image_closure_subset_closure_image complexProfile.continuous (mem_image_of_mem _ (h g))
      refine closure_mono ?_ hi
      rintro _ ⟨e,he,rfl⟩
      exact complexProfile_mem_krylov A B he
    rw [← complexProfile_re_im f]
    exact Submodule.add_mem _ (hm _) (Submodule.smul_mem _ _ (hm _))

end Ensemble

