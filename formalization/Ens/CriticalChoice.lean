module

public import Ens.ChoiceScheme

/-! Semisimple choices off the reserved saturated test and the real axis. -/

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

omit [CompactSpace X] in
theorem Regular.restrict {Ω Ω' : Set (X × ℂ)}
    (h : Regular D Γ Ω L M) (hg : Λ ⊆ Γ) (ho : Ω' ⊆ Ω) : Regular D Λ Ω' L M := by
  refine ⟨h.bound,fun x z hz a => ?_⟩
  obtain ⟨b,hb,he,hb'⟩ := h.lift x z (hg hz) a
  exact ⟨b,hb,he,fun w h => hb' w (ho h)⟩

theorem Setting.restrict (h : Setting D Γ ρ L m) (hk : IsCompact Λ) (hg : Λ ⊆ Γ)
    (hs : SymGraph ρ Λ) : Setting D Λ ρ L m := by
  obtain ⟨M,hM⟩ := h.reg
  exact ⟨hk,hg.trans h.sub,h.drift,hs,h.positive,h.inputs,h.size.restrict hg,
    ⟨M,hM.restrict hg hg⟩,h.enough⟩

theorem width_empty (h : ∀ x, (x,z) ∉ Γ) : width D Γ z = 0 := by
  have e : rowAt D Γ z = ⊥ := by
    rw [eq_bot_iff]
    intro ℓ hℓ
    exact show ℓ = 0 from ContinuousLinearMap.ext (fun f => hℓ f fun x hx => (h x hx).elim)
  rw [width,e,finrank_bot]

theorem critical_disk (h : Setting D Γ ρ 1 m) (hB : Fixed ρ _ B)
    (hr : ∀ z, RankAt D Γ z B) (hs : Slim D Γ m)
    (hk : ρ → ∀ x : ℝ, width D Γ x < m)
    (he : 0 < ε) (hn : ∀ z, (choices D Γ B 1 ε z).Nonempty) :
    Selectable D Γ ρ 1 B (disc D) (buffer m * (buffer m * ε)) := by
  have hm := mul_pos (buffer_pos m) he
  have hn' (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
      choices D Γ B 1 δ z ⊆ choices D Γ B 1 (buffer m*δ) z :=
    fun _ h => Choice.mono h (le_mul_of_one_le_left hδ.le (buffer_ge _))
  refine of_scheme h hB hr hk (α := ε) hm ⟨choice_open h B _,choice_open h B _,choice_open h B _,
    hn' _ he,hn' _ hm,hn,fun _ => stable_choices,fun _ => stable_choices,
    fun _ _ h _ h' => wide_path he h h',fun _ _ h _ h' => wide_path hm h h',
    choice_fills h hr (mul_pos (buffer_pos _) hm) hs⟩

theorem critical_selectable (h : Setting D (graph D) ρ 1 m) (ht : ThinTest D m)
    (hB : Fixed ρ _ B) (hr : ∀ z, RankAt D (graph D) z B) (hd : 0 < δ) :
    ∃ M > 0, ∀ Z : Set ℂ, IsCompact Z → SymSet ρ Z →
      Disjoint (stiff D B M ∪ axisPart ρ D) Z → Z ⊆ disc D →
      Selectable D (graph D) ρ 1 B Z δ := by
  let ε := δ / buffer m / buffer m
  have hp := buffer_pos m
  have he : 0 < ε := div_pos (div_pos hd hp) hp
  have e : buffer m * (buffer m * ε) = δ := by
    unfold ε
    rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  refine ⟨ε⁻¹,inv_pos.mpr he,fun Z hz hs hdis hZ => ?_⟩
  let Λ := graph D ∩ (Prod.snd ⁻¹' Z)
  have hg : Λ ⊆ graph D := inter_subset_left
  have hΛ := h.restrict (Λ := Λ) (h.compact.inter_right (hz.isClosed.preimage continuous_snd)) hg
    (fun r x z h' => ⟨h.sym r x z h'.1,hs r z h'.2⟩)
  have hr' (z) : RankAt D Λ z B := fun ℓ hℓ => hr z ℓ (row_mono hg hℓ)
  have hsl : Slim D Λ m := (strict_residual ht h.inputs h.size).mono fun z h' =>
    (h.size.width_le hg z).trans_lt h'
  have hw (z) (hn : z ∉ Z) : width D Λ z < m := by
    rw [width_empty (Γ := Λ) (z := z) (fun x h => hn h.2)]
    exact h.inputs
  have hk (r : ρ) (x : ℝ) : width D Λ x < m := hw _ (fun hx =>
    disjoint_left.mp hdis (Or.inr ⟨hZ hx,r,rfl⟩) hx)
  have hn z : (choices D Λ B 1 ε z).Nonempty := by
    by_cases h' : z ∈ Z
    · exact choice_off_stiff he (fun h => disjoint_left.mp hdis (Or.inl h) h') Λ
    exact strict_point hΛ (hr' _) (hw z h') he
  obtain ⟨U,hU,hU',hu⟩ := critical_disk hΛ hB hr' hsl hk he hn
  refine ⟨U,hU,hU',fun z h' => ?_⟩
  obtain ⟨hlead,A,hA,hg'⟩ := hu z (hZ h')
  exact ⟨hlead,A,by rwa [e] at hA,fun x hx => hg' x ⟨hx,h'⟩⟩

end Primary
end Ensemble

