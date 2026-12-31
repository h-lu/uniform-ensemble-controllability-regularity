module

public import Ens.Setting
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! Compact sets of normalized row tests, including arbitrary retained graphs. -/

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

abbrev WRow (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ) :=
  WeakDual ℂ C(X,V n)

def strong (ℓ : WRow X n) : ProfileDual X n := WeakDual.toStrongDual ℓ

abbrev RowPair (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ) := ℂ × WRow X n

def rowBall (D : C(X,Square n)) (Γ : Set (X × ℂ)) (Z : Set ℂ) (M : ℝ) :=
  {p : RowPair X n | p.1 ∈ Z ∧ ‖strong p.2‖ ≤ M ∧ strong p.2 ∈ rowAt D Γ p.1}

theorem row_eval_cont (g : C(X,V n)) :
    Continuous fun p : RowPair X n => strong p.2 g :=
  (WeakDual.eval_continuous g).comp continuous_snd

theorem near_at_open (D : C(X,Square n)) (hk : IsCompact Γ) (f : C(X,V n))
    (L : ℕ) (he : 0 < ε) :
    IsOpen {z | Near (slice D Γ z L) f ε} := by
  simp only [near_slice hk he]
  convert over_open hk continuous_snd (near_open (D.continuous.comp continuous_fst)
    continuous_snd (f.continuous.comp continuous_fst) L ε) using 1
  ext z
  simp
  grind

theorem bound_rows (hm : ‖ℓ‖ ≤ M) : ℓ ∈ rowAt D Γ z ↔
    ∀ f ε, 0 < ε → Near (slice D Γ z 1) f ε → ‖ℓ f‖ ≤ M*ε := by
  constructor
  · rintro h f ε he ⟨b,hb,hb'⟩
    have hz := h _ (SModEq.sub_mem.mp hb')
    rw [map_sub,sub_eq_zero] at hz
    rw [hz]
    exact (ℓ.le_opNorm _).trans (mul_le_mul hm hb.le (norm_nonneg _) ((norm_nonneg ℓ).trans hm))
  · intro h f hf
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have ht : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε he =>
      h f ε he (near_of_mem hf he))

theorem compact_rows {Z : Set ℂ} (D : C(X,Square n)) (hk : IsCompact Γ)
    (hz : IsCompact Z) (M : ℝ) : IsCompact (rowBall D Γ Z M) := by
  let T := {p : RowPair X n | ∀ (f : C(X,V n)) (ε : ℝ), 0 < ε →
    Near (slice D Γ p.1 1) f ε → ‖strong p.2 f‖ ≤ M*ε}
  have h : IsClosed T := by
    simp only [T,ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun ε => isClosed_iInter fun he => ?_
    convert ((near_at_open D hk f 1 he).preimage
      (continuous_fst (Y := WRow X n))).isClosed_compl.union
        (isClosed_le (row_eval_cont f).norm (continuous_const (y := M*ε))) using 1
    ext p
    simp [imp_iff_not_or]
  convert (hz.prod (WeakDual.isCompact_closedBall (0 : ProfileDual X n) M)).inter_right h using 1
  ext p
  change (_ ∧ _ ∧ _) ↔ (_ ∧ strong p.2 ∈ closedBall (0 : ProfileDual X n) M) ∧ p ∈ T
  have eq : strong p.2 ∈ closedBall (0 : ProfileDual X n) M ↔ ‖strong p.2‖ ≤ M := by
    rw [mem_closedBall,dist_zero_right (strong p.2)]
  rw [eq]
  exact ⟨fun ⟨hz,hm,h⟩ => ⟨⟨hz,hm⟩,(bound_rows hm).mp h⟩,
    fun ⟨⟨hz,hm⟩,h⟩ => ⟨hz,hm,(bound_rows hm).mpr h⟩⟩

def screen (D : C(X,Square n)) (Γ : Set (X × ℂ)) (Z : Set ℂ) (M : ℝ) (g : C(X,V n)) :=
  rowBall D Γ Z M ∩ {p | strong p.2 g = 1}

theorem screen_compact {Z : Set ℂ} (D : C(X,Square n)) (hk : IsCompact Γ)
    (hz : IsCompact Z) (M : ℝ) (g : C(X,V n)) : IsCompact (screen D Γ Z M g) :=
  (compact_rows D hk hz M).inter_right (isClosed_eq (row_eval_cont g) continuous_const)


theorem compact_lower {Y I : Type*} [TopologicalSpace Y] {S : Set Y} (hk : IsCompact S)
    {F : I → Y → ℂ} (hc : ∀ i, Continuous (F i)) (h : ∀ p ∈ S, ∃ i, F i p ≠ 0) :
    ∃ δ > 0, ∀ p ∈ S, ∃ i, δ < ‖F i p‖ := by
  have ha : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p ∈ S, ∃ i, δ < ‖F i p‖ := by
    apply compact_eventually hk
    intro p hp
    obtain ⟨i,hi⟩ := h p hp
    have ho := isOpen_lt (continuous_fst (Y := Y)) ((hc i).comp continuous_snd).norm
    have hh := ho.mem_nhds (x := ((0 : ℝ),p)) (norm_pos_iff.mpr hi)
    rw [nhds_prod_eq] at hh
    exact (show ∀ᶠ q : ℝ × Y in 𝓝 0 ×ˢ 𝓝 p, q.1 < ‖F i q.2‖ from hh).mono
      (fun q hq => ⟨i,hq⟩) |>.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)
  exact ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists

def Clear (D : C(X,Square n)) (Γ : Set (X × ℂ)) (Z : Set ℂ) (M : ℝ) (g : C(X,V n))
    (B : Tuple X n m) := ∀ p ∈ screen D Γ Z M g, ∃ i, strong p.2 (B i) ≠ 0

theorem clear_open {Z : Set ℂ} (D : C(X,Square n)) (hk : IsCompact Γ)
    (hz : IsCompact Z) (hm : 0 < M) (g : C(X,V n)) (m : ℕ) :
    IsOpen {B : Tuple X n m | Clear D Γ Z M g B} := by
  apply Metric.isOpen_iff.mpr
  intro B hB
  obtain ⟨δ,hd,h⟩ := compact_lower (screen_compact D hk hz M g) (fun i => row_eval_cont (B i)) hB
  refine ⟨δ/M,div_pos hd hm,fun C hc p hp => ?_⟩
  obtain ⟨i,hi⟩ := h p hp
  refine ⟨i,fun he => ?_⟩
  have hi' : ‖(B-C) i‖ < δ/M := (norm_le_pi_norm _ _).trans_lt (by
    rwa [← dist_eq_norm,dist_comm])
  have hle := ((strong p.2).le_opNorm ((B-C) i)).trans
    (mul_le_mul_of_nonneg_right hp.1.2.1 (norm_nonneg _))
  have hb := hle.trans_lt ((lt_div_iff₀' hm).mp hi')
  rw [Pi.sub_apply,map_sub,he,sub_zero] at hb
  exact hi.not_ge hb.le

end Primary
end Ensemble
