module

public import Ens.Peak

/-! The local coefficient estimate of Lemma holbound for a rectangular stack. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {d j : ℕ} {U : Set ℂ} {a : ℂ}

abbrev StackIndex (d j : ℕ) := Fin (j+1) × Fin d
abbrev StackSpace (d j : ℕ) := StackIndex d j → ℂ

def RepresentsJets (W : ℂ → E →L[ℂ] StackSpace d j) (U : Set ℂ)
    (P : ℂ → E) (H : Fin d → ℂ → ℂ) : Prop :=
  ∀ z ∈ U, ∀ t : StackIndex d j, dbJ t.1.val (H t.2) z = W z (P z) t

theorem stack_estimate_constants (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (j+1)) {U T : Set ℂ} {g : ℂ → ℂ} {a v : ℂ} {r M : ℝ},
      IsOpen U → IsCompact T → T ⊆ U → ContDiffOn ℝ j g U → 0 < r → r ≤ 1 →
      closedBall a (r * δ) ⊆ T →
      (∀ z ∈ closedBall a (r * δ), ‖dbJ k.val g z - v‖ ≤ M) →
      0 ≤ ‖v‖ - M → r ^ (j + 2) * (‖v‖ - M) ≤ C * areaNorm T g := by
  choose B hB hb using (fun k : Fin (j+1) => dbJ_disk_estimate k.val hδ)
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  refine ⟨C,lt_of_lt_of_le (hB 0) (hC (mem_range_self 0)),?_⟩
  intro k U T g a v r M ho hT hTU hg hr hr1 hs hm hn
  have hk : k.val ≤ j := Nat.le_of_lt_succ k.isLt
  have he := hb k ho hT hTU (hg.of_le (by exact_mod_cast hk)) hr hs hm
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1
    (Nat.add_le_add_right hk 2)) hn).trans (he.trans
      (mul_le_mul_of_nonneg_right (hC (mem_range_self k)) (areaNorm_nonneg _ _)))

/-- A local L¹ bound for every holomorphic coefficient vector. The stack can be
rectangular. A weighted maximum and Schwarz give the oscillation estimate
against a fixed smooth test rescaled about the maximum. -/
theorem holbound (ho : IsOpen U) (ha : a ∈ U)
    {W : ℂ → E →L[ℂ] StackSpace d j} (hw : ContinuousAt W a) (hi : Function.Injective (W a)) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ closedBall a R ⊆ U ∧
      ∀ (P : ℂ → E) (H : Fin d → ℂ → ℂ) (η : ℝ), 0 ≤ η →
      DifferentiableOn ℂ P U → (∀ i, ContDiffOn ℝ j (H i) U) → RepresentsJets W U P H →
      (∀ i, areaNorm (closedBall a R) (H i) ≤ η) →
      ∀ x ∈ closedBall a (R/2), ‖P x‖ ≤ C * η := by
  obtain ⟨c,hc,hlo⟩ := lin_lower (W a) hi
  obtain ⟨ε,δ,hε,hδ,hδ',hos⟩ := oscillation_constants (W a) (j+2) hc
  obtain ⟨B,hB,hb⟩ := stack_estimate_constants j hδ
  obtain ⟨R,hR,hU⟩ := nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem (ho.mem_nhds ha)
    (Filter.inter_mem (closedBall_mem_nhds a zero_lt_one)
      (hw.preimage_mem_nhds (closedBall_mem_nhds (W a) hε))))
  let r := min R 1
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := min_le_right _ _
  have hT : closedBall a r ⊆ U := (closedBall_subset_closedBall (min_le_left R 1)).trans
    (hU.trans inter_subset_left)
  let C := B / ((r/4)^(j+2)*c)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨r,C,hr,hC,hT,?_⟩
  intro P H η hη hP hH he hm x hx
  by_cases hpx : P x = 0
  · rw [hpx,norm_zero]; positivity
  obtain ⟨b,t,ht,htr,hpb,hsub,hpeak,hp⟩ := peak_point (j+2) (by omega) hr
    (hP.continuousOn.mono hT) hx hpx
  have hp' : 0 < ‖P b‖ := norm_pos_iff.mpr hpb
  have hwt (w) (hw' : w ∈ closedBall b (t*δ)) : ‖W w (P w) - W a (P b)‖ ≤ c * ‖P b‖ := by
    have hw1 := closedBall_subset_closedBall (mul_le_of_le_one_right ht.le hδ'.le) hw'
    have hw2 := hU (closedBall_subset_closedBall (min_le_left R 1) (hsub hw1))
    refine hos _ _ _ ?_ (hp _ hw1) (peak_oscillation hδ hδ' (by positivity) ht
      (hP.mono (ball_subset_closedBall.trans (hsub.trans hT))) hp hw')
    exact (dist_eq_norm (W w) (W a)) ▸ mem_closedBall.mp hw2.2.2
  have hlarge : ∃ i, 2*c*‖P b‖ ≤ ‖W a (P b) i‖ := by
    by_contra! h
    have he' : ‖W a (P b)‖ < 2*c*‖P b‖ :=
      (pi_norm_lt_iff (by positivity)).mpr h
    exact he'.not_ge (hlo (P b))
  obtain ⟨i,hi'⟩ := hlarge
  have ht' : closedBall b (t*δ) ⊆ closedBall a r :=
    (closedBall_subset_closedBall (mul_le_of_le_one_right ht.le hδ'.le)).trans hsub
  have hos' (w) (hw' : w ∈ closedBall b (t*δ)) :
      ‖dbJ i.1.val (H i.2) w - W a (P b) i‖ ≤ c * ‖P b‖ := by
    rw [he w (hT (ht' hw')) i]
    exact (norm_le_pi_norm (W w (P w) - W a (P b)) i).trans (hwt w hw')
  have hh := (hb i.1 ho (isCompact_closedBall a r) hT (hH i.2)
    ht (htr.trans hr1) ht' hos' (by nlinarith)).trans
      (mul_le_mul_of_nonneg_left (hm i.2) hB.le)
  have h' : c * ‖P b‖ ≤ ‖W a (P b) i‖ - c * ‖P b‖ := by linarith
  have hf := (mul_le_mul_of_nonneg_left h' (pow_pos ht (j+2)).le).trans hh
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = ((r/4)^(j+2)*‖P x‖)*c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpeak hc.le
    _ ≤ B * η := by rw [mul_assoc,mul_comm ‖P b‖ c]; exact hf

end Ensemble

