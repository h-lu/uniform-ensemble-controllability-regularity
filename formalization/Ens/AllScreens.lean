module

public import Ens.Shift

/-! A single countable family of closed bounded tests detects every nonzero row. -/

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

theorem zero_of_fixed (ρ : Prop) (h : ∀ f : C(X,V n), Fixed ρ _ f → ℓ f = 0) : ℓ = 0 := by
  ext f
  have h₁ := h (f + star f) (fun _ => by rw [star_add,star_star,add_comm])
  have h₂ := h (Complex.I • (f-star f)) (fun _ => by
    rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I]
    exact calc
      _ = -(Complex.I • (star f - f)) := neg_smul _ _
      _ = _ := by rw [smul_sub,neg_sub,smul_sub])
  rw [map_add] at h₁
  rw [map_smul,map_sub,smul_eq_mul,mul_eq_zero] at h₂
  rw [sub_eq_zero.mp (h₂.resolve_left Complex.I_ne_zero)] at h₁
  rw [sub_eq_zero.mp (h₂.resolve_left Complex.I_ne_zero)]
  exact (add_self_eq_zero.mp h₁)

theorem RankAt.reflect (h : Setting D Γ ρ L m) (hr : ρ) (hB : Fixed ρ _ B)
    (hz : RankAt D Γ (conj z) B) : RankAt D Γ z B := by
  intro ℓ hℓ he
  ext f
  obtain ⟨a,ha⟩ := hz.mod_one (h.size.rows _) (star f)
  have hm := star_slice h.drift h.sym hr ha
  rw [starRingEnd_self_apply,star_sub,star_star,star_mix,hB hr] at hm
  have ht := hℓ _ hm
  simpa [mix_apply,map_sum,he] using ht

abbrev TestProfile (ρ : Prop) (X : Type u) [MetricSpace X] (n) :=
  {f : C(X,V n) // Fixed ρ _ f}

theorem rank_of_screens {b : ℕ → TestProfile ρ X n} (hb : DenseRange b)
    (hc : ∀ i j : ℕ, Clear D Γ Z (j+1) (b i).val B) (hz : z ∈ Z) :
    RankAt D Γ z B := by
  intro ℓ hℓ hi
  apply zero_of_fixed ρ
  intro f hf
  apply hb.induction_on (p := fun f => ℓ f.val = 0) ⟨f,hf⟩
    (isClosed_eq (ℓ.continuous.comp continuous_subtype_val) continuous_const)
  intro i
  by_contra h
  let q := (ℓ (b i).val)⁻¹ • ℓ
  obtain ⟨j,hj⟩ := exists_nat_ge ‖q‖
  let p : RowPair X n := (z,StrongDual.toWeakDual q)
  have hp : p ∈ screen D Γ Z (j+1) (b i).val :=
    ⟨⟨hz,hj.trans (le_add_of_nonneg_right zero_le_one),(rowAt _ _ _).smul_mem _ hℓ⟩,
      show q _ = 1 by simp [q,h]⟩
  obtain ⟨l,hl⟩ := hc i j p hp
  exact hl (show q (B l) = 0 by simp [q,hi])

def CanChange (D : C(X,Square n)) (Γ) (ρ : Prop) (L) (F Z : Set ℂ) (m : ℕ) :=
  ∀ (g : C(X,V n)), Fixed ρ _ g → ∀ M > 0, ∀ B : Tuple X n m, Fixed ρ _ B →
    ∀ ε > 0, ∃ A, A ∈ family D Γ ρ L F B ∧ dist A B < ε ∧ Clear D Γ Z M g A

theorem CanChange.ranks (h : CanChange D Γ ρ L F Z m) (hk : IsCompact Γ)
    (hz : IsCompact Z) (B₀ : Tuple X n m) :
    ∀ᶠ B : Fam D Γ ρ L F B₀ in residual _, ∀ z ∈ Z, RankAt D Γ z B.val := by
  let : Nonempty (TestProfile ρ X n) := ⟨0,fun _ => star_zero _⟩
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq (TestProfile ρ X n)
  suffices hh : ∀ᶠ B : Fam D Γ ρ L F B₀ in residual _, ∀ i j : ℕ,
      Clear D Γ Z (j+1) (b i).val B.val from hh.mono fun _ hh z hz => rank_of_screens hb hh hz
  refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j => ?_
  apply residual_of_dense_open
  · exact (clear_open D hk hz (show 0 < (j:ℝ)+1 by positivity) _ m).preimage continuous_subtype_val
  intro B
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨A,hA,hd,hc⟩ := h _ (b i).property (j+1) (by positivity) B.val B.property.1 ε he
  exact ⟨⟨A,hA.1,B.property.2.trans hA.2⟩,hc,by rw [dist_comm]; exact hd⟩

end Primary
end Ensemble

