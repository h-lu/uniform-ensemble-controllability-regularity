module

public import Ens.MovingTaylor

/-! Compactness for estimates with a varying base point. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

variable {U V E : Type*} [TopologicalSpace U] {K : Set U} {l' : Filter V}
  [NormedAddCommGroup E]

theorem compact_eventually (hk : IsCompact K) {P : V → U → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p : V × U in l' ×ˢ 𝓝[K] x, P p.1 p.2) :
    ∀ᶠ v in l', ∀ x ∈ K, P v x := by
  refine hk.induction_on (p := fun s => ∀ᶠ v in l', ∀ x ∈ s, P v x)
    (Eventually.of_forall (by simp)) (fun _ _ hst h => h.mono fun v hv x hx => hv x (hst hx))
    (fun _ _ hs ht => (hs.and ht).mono fun v hv x hx => hx.elim (hv.1 x) (hv.2 x)) ?_
  intro x hx
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp (h x hx)
  exact ⟨{x | b x},hb,ha.mono fun _ hv _ hy => h hv hy⟩

theorem compact_zero (hk : IsCompact K) {F : V → U → E} (he : 0 < ε)
    (h : ∀ x ∈ K, Tendsto (fun p : V × U => F p.1 p.2) (l' ×ˢ 𝓝[K] x) (𝓝 0)) :
    ∀ᶠ v in l', ∀ x ∈ K, ‖F v x‖ < ε := by
  apply compact_eventually hk
  intro x hx
  exact (h x hx).norm.eventually (gt_mem_nhds (by simpa using he))

theorem lim_mul_bounded {F G : V → ℂ} (hf : Tendsto F l' (𝓝 0))
    {C : ℝ} (hg : ∀ᶠ v in l', ‖G v‖ ≤ C) :
    Tendsto (fun v => F v * G v) l' (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun v => ‖F v‖ * C) ?_ ?_
  · filter_upwards [hg] with v hv
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  · simpa using hf.norm.mul_const C

theorem lim_moving {F G : V → ℂ} (hf : Tendsto F l' (𝓝 z)) (hg : Tendsto G l' (𝓝 z))
    (P : Polynomial ℂ) (j k : ℕ) :
    Tendsto (fun v => moving P j k (F v) (G v)) l' (𝓝 ((pd j P).eval z)) := by
  have hc : Continuous (fun x : ℂ × ℂ => moving P j k x.1 x.2) := by
    unfold moving
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((ev_entire (pd (j+i) P)).continuous.comp continuous_snd).mul
      ((continuous_fst.sub continuous_snd).pow _)).div_const _
  have h := hc.continuousAt.tendsto.comp (hf.prodMk_nhds hg)
  simpa only [Function.comp_def,moving_same] using h

end Ensemble

