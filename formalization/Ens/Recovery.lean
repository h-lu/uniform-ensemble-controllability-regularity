module

public import Ens.Refinement

/-! Recover all lower derivatives uniformly despite increasing graph lengths. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

namespace Curves

variable {Q : ℕ → Polynomial ℂ}

theorem Refinement.uniform_deriv (h : Refinement J φ P L Q) (hc : ContDiff ℝ 1 φ)
    (hk : IsCompact J) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ J, ∀ t ∈ J, ‖moveDiff P L k φ Q n (nextLine n φ x) t‖ < ε := by
  have hu : ∀ᶠ n in atTop, ∀ y ∈ J ×ˢ J,
      ‖moveDiff P L k φ Q n (nextLine n φ y.1) y.2‖ < ε := by
    apply compact_zero (hk.prod hk) he
    intro y _
    let l := (atTop : Filter ℕ) ×ˢ 𝓝[J ×ˢ J] y
    have hs : Tendsto Prod.snd l (𝓝 y) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hm : ∀ᶠ p in l, p.2 ∈ J ×ˢ J := tendsto_snd.eventually self_mem_nhdsWithin
    exact h.move_limit hc tendsto_fst hs.snd_nhds (hm.mono fun _ hp => hp.2)
      (next_limit hc.continuous tendsto_fst hs.fst_nhds) k
  exact hu.mono fun _ hh x hx t ht => hh (x,t) ⟨hx,ht⟩

theorem Refinement.start (h : Refinement J φ P (j+k+1) Q) (n) (w) :
    moving (Q n) j k w (nextLine n φ 0) - moving P j k w (follows n φ 0) = 0 := by
  have h1 : nextLine n φ 0 = line φ 0 := by simp [nextLine,line]
  rw [h1,follows,clock_at_zero,sub_eq_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h.initial _ _ (by omega)]

theorem Refinement.uniform_low (h : Refinement J φ P (j+k+1) Q) (hc : ContDiff ℝ 1 φ)
    (hk : IsCompact J) (hv : Convex ℝ J) (h0 : 0 ∈ J) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ J,
      ‖(pd j (Q n)).eval (nextLine n φ x) - (pd j P).eval (line φ x)‖ < ε := by
  have hm : ∀ᶠ n in atTop, ∀ x ∈ J, ‖moving P j k (nextLine n φ x) (follows n φ x) -
      (pd j P).eval (line φ x)‖ < ε/2 := by
    apply compact_zero hk (half_pos he)
    intro x _
    let l := (atTop : Filter ℕ) ×ˢ 𝓝[J] x
    have hs : Tendsto Prod.snd l (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have h1 := lim_moving (next_limit hc.continuous tendsto_fst hs)
      (follows_limit hc.continuous tendsto_fst hs) P j k
    have h2 := (((ev_entire (pd j P)).continuous.comp (line_cont hc.continuous)).continuousAt
      (x := x)).tendsto.comp hs
    simpa only [Function.comp_apply,ev,sub_self] using! h1.sub h2
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  let δ := ε/2 / (|R|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h.uniform_deriv hc hk k hd,hm] with n hn hm'
  intro x hx
  let w := nextLine n φ x
  have h1 := hv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (move_deriv hc P j k Q n w t).hasDerivWithinAt)
    (fun t ht => (hn x hx t ht).le) h0 hx
  rw [h.start,sub_zero,sub_zero,moving_same] at h1
  have hb : ‖x‖ ≤ R := by simpa using hR hx
  have he' : δ*‖x‖ < ε/2 := (mul_lt_mul_of_pos_left
    (hb.trans_lt ((le_abs_self R).trans_lt (lt_add_one _))) hd).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (moving P j k w (follows n φ x)) _).trans_lt ?_
  exact (add_lt_add (h1.trans_lt he') (hm' x hx)).trans_eq (add_halves _)

theorem Refinement.uniform_high (h : Refinement J φ P L Q) (hc : ContDiff ℝ 1 φ)
    (hk : IsCompact J) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ J, ‖(pd L (Q n)).eval (nextLine n φ x)‖ < ε := by
  apply compact_zero hk he
  intro x _
  exact h.high hc tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds)
    (tendsto_snd.eventually self_mem_nhdsWithin)

end Curves
end Ensemble

