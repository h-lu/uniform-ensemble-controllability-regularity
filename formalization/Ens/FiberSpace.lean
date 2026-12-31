module

public import Ens.Active
public import Ens.Dual
public import Ens.ClosureDual

/-! The finite spectral quotient and the space of left eigenfunctionals. -/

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

def slice (D : C(X,Square n)) (Γ : Set (X × ℂ)) (z : ℂ) (L : ℕ) :
    Submodule ℂ C(X,V n) where
  carrier := {f | ∀ x, (x,z) ∈ Γ → f x ∈ lost (op (D x)) z L}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' ha hb x hx := Submodule.add_mem _ (ha x hx) (hb x hx)
  smul_mem' c _ ha x hx := Submodule.smul_mem _ c (ha x hx)

omit [CompactSpace X] in
theorem slice_closed (D : C(X,Square n)) (Γ) (z : ℂ) (L) : IsClosed (slice D Γ z L : Set C(X,V n)) := by
  change IsClosed {f : C(X,V n) | ∀ x, (x,z) ∈ Γ → f x ∈ lost (op (D x)) z L}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    (Submodule.isClosed_of_finiteDimensional (lost _ _ _)).preimage (continuous_eval_const _)

def rowAt (D : C(X,Square n)) (Γ : Set (X × ℂ)) (z : ℂ) : Submodule ℂ (ProfileDual X n) where
  carrier := {ℓ | ∀ f ∈ slice D Γ z 1, ℓ f = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb f hf := by rw [add_apply,ha f hf,hb f hf,add_zero]
  smul_mem' c _ ha f hf := by rw [smul_apply,ha f hf,smul_zero]

theorem slice_iff : f ∈ slice D Γ z 1 ↔ ∀ ℓ ∈ rowAt D Γ z, ℓ f = 0 := by
  refine ⟨fun hf _ hl => hl f hf,fun h => ?_⟩
  exact (slice_closed _ _ _ _).closure_subset (closure_of_dual (slice D Γ z 1) h)

theorem row_mono (hg : Γ ⊆ Λ) : rowAt D Γ z ≤ rowAt D Λ z :=
  fun _ hl _ hf => hl _ (fun _ hx => hf _ (hg hx))

def move (D : C(X,Square n)) (z : ℂ) := act D - z • ContinuousLinearMap.id ℂ C(X,V n)

@[simp] theorem move_apply (D : C(X,Square n)) (z : ℂ) (f : C(X,V n)) (x) :
    move D z f x = shift (op (D x)) z (f x) := rfl

theorem move_mem (D : C(X,Square n)) (z : ℂ) (f : C(X,V n)) (Γ) :
    move D z f ∈ slice D Γ z 1 := by
  intro x _
  exact ⟨f x,by rw [pow_one,move_apply]⟩

theorem row_eigen (hl : ℓ ∈ rowAt D Γ z) (f : C(X,V n)) : ℓ (act D f) = z * ℓ f := by
  have h := hl _ (move_mem D z f Γ)
  change ℓ (act D f - z • f) = 0 at h
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h

omit [CompactSpace X] in
theorem graph_eq (hD : ∀ x, D x = (A x).map ι) : (x,z) ∈ graph D ↔ x ∈ fiber ι A z := by
  change z ∈ spectrum ℂ (op (D x)) ↔ (operator ι A x).HasEigenvalue z
  rw [hD,End.hasEigenvalue_iff_mem_spectrum]
  rfl

theorem rows_le_left (hD : ∀ x, D x = (A x).map ι) (hf : (fiber ι A z).Finite)
    (hl : ℓ ∈ rowAt D Γ z) : ℓ ∈ leftRows ι A z :=
  eigen_mem_leftRows hD (row_eigen hl) hf

theorem left_le_rows (hD : ∀ x, D x = (A x).map ι) (hl : ℓ ∈ leftRows ι A z) :
    ℓ ∈ rowAt D (graph D) z := by
  obtain ⟨hf,b,hb,he⟩ := hl
  intro f h
  rw [he f]
  refine Finset.sum_eq_zero fun x hx => ?_
  have ht := hf.mem_toFinset.mp hx
  obtain ⟨v,hv⟩ := h x ((graph_eq hD).mpr ht)
  rw [pow_one,shift_apply,hD] at hv
  rw [← hv]
  let r := WithLp.toLp 2 (b x)
  change pairRow r (op ((A x).map ι) v - z • v) = 0
  rw [map_sub,map_smul,op,pairRow_eigen (mem_rowSpace.mpr (show r.ofLp ᵥ* _ = z • r.ofLp from hb x ht)),
    smul_eq_mul,sub_self]

theorem rowAt_eq (hD : ∀ x, D x = (A x).map ι) (hf : (fiber ι A z).Finite) :
    rowAt D (graph D) z = rowSubspace ι A z hf := by
  ext ℓ
  rw [rowSubspace,← show ℓ ∈ leftRows ι A z ↔ ℓ ∈ LinearMap.range (rowSum ι A z hf.toFinset)
    from Set.ext_iff.mp (leftRows_eq_range ι A z hf) ℓ]
  exact ⟨rows_le_left hD hf,left_le_rows hD⟩


theorem near_slice (hk : IsCompact Γ) (he : 0 < ε) :
    Near (slice D Γ z L) f ε ↔ ∀ x, (x,z) ∈ Γ → Near (lost (op (D x)) z L) (f x) ε := by
  constructor
  · rintro ⟨b,hb,h⟩ x hx
    exact ⟨b x,(b.norm_coe_le_norm x).trans_lt hb,SModEq.sub_mem.mpr ((SModEq.sub_mem.mp h) _ hx)⟩
  intro ht
  let S (x) := ball (0 : V n) ε ∩ {a | (x,z) ∈ Γ → f x ≡ a [SMOD lost (op (D x)) z L]}
  have hS (x) : Convex ℝ (S x) := by
    apply (convex_ball _ _).inter
    intro a ha b hb c d hc hd he hx
    exact (convex_mod _ _ (SModEq.symm (ha hx)) (SModEq.symm (hb hx)) hc hd he).symm
  obtain ⟨b,hb⟩ := exists_continuous_forall_mem_convex_of_local hS (fun x => by
    by_cases hx : (x,z) ∈ Γ
    · obtain ⟨b,hb⟩ := near_iff.mp (ht x hx)
      let v (y) := f y - (shift (op (D y)) z ^ L) b
      have hv : Continuous v := f.continuous.sub
        (power_cont D.continuous continuous_const continuous_const L)
      refine ⟨{y | ‖v y‖ < ε},(isOpen_lt hv.norm continuous_const).mem_nhds hb,
        v,hv.continuousOn,fun y hy => ⟨mem_ball_zero_iff.mpr hy,fun _ => ?_⟩⟩
      rw [SModEq.sub_mem]
      exact ⟨b,by simp [v]⟩
    exact ⟨{y | (y,z) ∉ Γ},(hk.isClosed.isOpen_compl.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hx,fun _ => 0,continuousOn_const,
      fun _ hy => ⟨mem_ball_zero_iff.mpr (by simpa using he),fun hz => (hy hz).elim⟩⟩)
  exact ⟨b,(ContinuousMap.norm_lt_iff b he).mpr (fun x => mem_ball_zero_iff.mp (hb x).1),
    SModEq.sub_mem.mpr (fun x hx => SModEq.sub_mem.mp ((hb x).2 hx))⟩

end Primary
end Ensemble
