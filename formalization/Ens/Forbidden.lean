module

public import Ens.Rim
public import Ens.ThinSaturation

/-! Affine dimension of the forbidden shifts in a normalized row test. -/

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

variable {F Z Y : Set ℂ} {U : ℂ → Col L m} {B₀ B₁ B₂ : Tuple X n m}

open Ensemble.Selection

abbrev RScalars (m : ℕ) := Fin m → ℝ

def embed (m : ℕ) : RScalars m →ₗ[ℝ] Scalars m where
  toFun x j := x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Complex.real_smul]

@[simp] theorem embed_apply (x : RScalars m) (j) : embed m x j = x j := rfl

@[simp] theorem star_embed (x : RScalars m) : star (embed m x) = embed m x := by
  funext j
  simp [Pi.star_apply]

@[simp] theorem embed_norm (x : RScalars m) : ‖embed m x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      by simpa only [embed_apply,Complex.norm_real] using norm_le_pi_norm x j
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      by simpa only [embed_apply,Complex.norm_real] using norm_le_pi_norm (embed m x) j

def realPart (W : Submodule ℂ (Scalars m)) : Submodule ℝ (RScalars m) :=
  (W.restrictScalars ℝ).comap (embed m)

theorem dim_real_part (W : Submodule ℂ (Scalars m)) :
    finrank ℝ (realPart W) ≤ finrank ℂ W := by
  let L : realPart W × realPart W →ₗ[ℝ] Scalars m :=
    ((embed m).comp (realPart W).subtype).comp (LinearMap.fst _ _ _) +
    Complex.I • (((embed m).comp (realPart W).subtype).comp (LinearMap.snd _ _ _))
  let u := LinearMap.codRestrict (W.restrictScalars ℝ) L fun p =>
    W.add_mem (show embed m p.1.val ∈ W from p.1.property)
      (W.smul_mem Complex.I (show embed m p.2.val ∈ W from p.2.property))
  have hin : Function.Injective u := by
    intro a b h
    have e (j : Fin m) : (a.1.val j : ℂ) + Complex.I * a.2.val j =
        b.1.val j + Complex.I * b.2.val j := congrFun (Subtype.ext_iff.mp h) j
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) (Subtype.ext (funext fun j => ?_))
    · simpa using congrArg Complex.re (e j)
    · simpa using congrArg Complex.im (e j)
  have hd := LinearMap.finrank_le_finrank_of_injective hin
  rw [finrank_prod] at hd
  change _ ≤ finrank ℝ W at hd
  rw [← finrank_mul_finrank ℝ ℂ W,Complex.finrank_real_complex] at hd
  omega

def forbidden (D : C(X,Square n)) (Γ) (Z) (M) (g : C(X,V n)) (B : Tuple X n m) (z : ℂ) :=
  {a : Scalars m | ∃ ℓ, (z,ℓ) ∈ screen D Γ Z M g ∧ ∀ i, a i = -strong ℓ (B i)}

theorem forbidden_closed (D : C(X,Square n)) (hk : IsCompact Γ) (hz : IsCompact Z) (M)
    (g : C(X,V n)) (B : Tuple X n m) :
    IsClosed {p : ℂ × Scalars m | p.2 ∈ forbidden D Γ Z M g B p.1} := by
  let q : RowPair X n → ℂ × Scalars m := fun p => (p.1, fun i => -strong p.2 (B i))
  have h : Continuous q := continuous_fst.prodMk (continuous_pi fun i => (row_eval_cont _).neg)
  convert ((screen_compact D hk hz M g).image h).isClosed using 1
  ext ⟨z,a⟩
  constructor
  · rintro ⟨ℓ,hℓ,e⟩
    exact ⟨(z,ℓ),hℓ,Prod.ext rfl (funext fun i => (e i).symm)⟩
  · rintro ⟨⟨z,ℓ⟩,hℓ,h'⟩
    rw [← h']
    exact ⟨ℓ,hℓ,fun _ => rfl⟩

theorem forbidden_dim (hs : Size D Γ m) {a : Scalars m} (ha : a ∈ forbidden D Γ Z M g B z) :
    ∃ W : Submodule ℂ (Scalars m), finrank ℂ W < width D Γ z ∧
      ∀ b ∈ forbidden D Γ Z M g B z, b - a ∈ W := by
  let := hs.rows z
  let L : rowAt D Γ z →ₗ[ℂ] ℂ :=
    { toFun p := p.val g
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨p,hp,hp'⟩ := ha
  let p' : rowAt D Γ z := ⟨strong p,hp.1.2.2⟩
  have e : L p' = 1 := hp.2
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr fun x => ⟨x • p',by simp [e]⟩
  have hd := L.finrank_range_add_finrank_ker
  rw [hr,finrank_top,finrank_self] at hd
  refine ⟨L.ker.map (inspectRow D Γ z B), (Submodule.finrank_map_le _ _).trans_lt
    (by unfold width; omega),?_⟩
  rintro b ⟨q,hq,hq'⟩
  let q' : rowAt D Γ z := ⟨strong q,hq.1.2.2⟩
  refine ⟨p'-q',LinearMap.mem_ker.mpr (by rw [map_sub,e,show L q' = 1 from hq.2,sub_self]),?_⟩
  funext i
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,inspect_apply,inspect_apply,hp',hq']
  change strong p _ - strong q _ = _
  abel


theorem forbidden_thin (hs : Size D Γ m) (hn : 0 < m) :
    ThinBy 1 (forbidden D Γ Z M g B z) := by
  rcases (forbidden D Γ Z M g B z).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · refine ⟨0,⊥,?_,by simp [he]⟩
    rw [← finrank_mul_finrank ℝ ℂ (Scalars m),Complex.finrank_real_complex]
    simp [Scalars]
    omega
  obtain ⟨W,hW,h⟩ := forbidden_dim hs ha
  refine ⟨a,W.restrictScalars ℝ,?_,h⟩
  change 1 + finrank ℝ W < _
  rw [← finrank_mul_finrank ℝ ℂ (Scalars m),← finrank_mul_finrank ℝ ℂ W,
    Complex.finrank_real_complex]
  have := hs.bound z
  rw [show finrank ℂ (Scalars m) = m by simp [Scalars]]
  omega

theorem forbidden_strict (hs : Size D Γ m) (hz : width D Γ z < m)
    (ha : (forbidden D Γ Z M g B z).Nonempty) :
    ThinBy 2 (forbidden D Γ Z M g B z) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨W,hW,h⟩ := forbidden_dim hs ha
  refine ⟨a,W.restrictScalars ℝ,?_,h⟩
  change 2 + finrank ℝ W < _
  rw [← finrank_mul_finrank ℝ ℂ (Scalars m),← finrank_mul_finrank ℝ ℂ W,
    Complex.finrank_real_complex]
  rw [show finrank ℂ (Scalars m) = m by simp [Scalars]]
  omega

theorem real_thin (hs : Size D Γ m) (hz : width D Γ z < m)
    (ha : ((embed m) ⁻¹' forbidden D Γ Z M g B z).Nonempty) :
    ThinBy 1 ((embed m) ⁻¹' forbidden D Γ Z M g B z) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨W,hW,h⟩ := forbidden_dim hs (show embed m a ∈ _ from ha)
  refine ⟨a,realPart W,?_,fun b hb => ?_⟩
  · have := dim_real_part W
    rw [show finrank ℝ (RScalars m) = m by simp [RScalars]]
    omega
  · change embed m (b-a) ∈ W
    rw [map_sub]
    exact h _ hb

end Primary
end Ensemble

