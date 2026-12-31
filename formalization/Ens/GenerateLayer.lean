module

public import Ens.ApplyMask

/-! Generation of one restriction kernel in the joint quotient. -/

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

variable {Ω Δ : Set (X × ℂ)} {P : Pol m}

variable {U W : Set (X × ℂ)} {χ : C(X × ℂ,ℝ)}

theorem Size.weaken (h : Size D Γ m) (hk : m ≤ k) : Size D Γ k :=
  ⟨h.samples,h.rows,fun z => (h.bound z).trans hk⟩

theorem generate_layer (hn : 0 < n) (hd : RealDrift ρ D) (hs : Size D (graph D) m)
    (hΩ : Ω ⊆ graph D) (ho : IsCompact Ω) (hr : SymGraph ρ Ω)
    (hΔ : Δ ⊆ Ω) (hc : IsCompact Δ) (hΔ' : SymGraph ρ Δ)
    (hreg : ∀ Γ, IsCompact Γ → Γ ⊆ Ω \ Δ → ∃ M, Regular D Γ Ω n M) :
    ∃ B : Tuple X n (m+1), Fixed ρ _ B ∧ Spans D Ω Δ B := by
  apply layer_generic
  intro B hB f hf ε δ he hδ
  obtain ⟨U,A,g,hu,hΔU,hA,ha,hg,hg',ha'⟩ := supported_data hd hΔ' (hΔ.trans hΩ) hc
    hB hf (half_pos he) (half_pos hδ)
  obtain ⟨Γ,χ,hχ⟩ := mask_exists ho hr hc.isClosed hΔ' hu hΔU
  obtain ⟨M,hM⟩ := hreg Γ hχ.compact hχ.sub
  obtain ⟨Λ,hactive,hΛ⟩ := hχ.active ho hΩ hM
  have hΓ : Γ ⊆ Ω := hχ.sub.trans sdiff_subset
  have hsize := hs.restrict (hΓ.trans hΩ)
  have h : Setting D Γ ρ n (m+1) :=
    ⟨hχ.compact,hΓ.trans hΩ,hd,hχ.sym,hn,Nat.succ_pos _,
      hsize.weaken (Nat.le_succ _),⟨M,hM.restrict Subset.rfl hΓ⟩,fun _ => enough_n _⟩
  have hx := div_pos (half_pos hδ) hactive.pos
  obtain ⟨C,hC,hC',hgen⟩ := strict_close h (fun z => Nat.lt_succ_of_le (hsize.bound z)) hA hx
  obtain ⟨B',hb,hcost,hmatch⟩ := hχ.lift hactive hΛ hr hd hΔ hA hC ha' hx hC'
  rw [mul_div_cancel₀ _ hactive.pos.ne'] at hcost
  exact ⟨B',hb,(dist_triangle B' A B).trans_lt ((add_lt_add_of_le_of_lt hcost ha).trans_eq
    (add_halves δ)),(hχ.works hactive hΛ hmatch hg' hgen (half_pos he)).triangle (by linarith)⟩

theorem generate_step (hn : 0 < n) (hd : RealDrift ρ D) (hs : Size D (graph D) m) (k : ℕ) :
    ∃ B : Tuple X n (m+1), Fixed ρ _ B ∧ Spans D (levelGraph D k) (levelGraph D (2*k)) B :=
  generate_layer hn hd hs (fun _ h => h.1) (level_compact D k) (sym_level hd k)
    (level_mono D (by omega)) (level_compact _ _) (sym_level hd _)
    (fun _ hc hΓ => level_regular hc hΓ n)

end Primary
end Ensemble

