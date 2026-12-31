module

public import Ens.TopData
public import Ens.Direction

/-! A real leading-vector perturbation invisible in the lower coefficient requests. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

variable {G H : ℝ → ℝ → ℂ} {h : ℝ → ℂ}

variable {ρ : Prop}

def spike (i : Fin L) (a : ℂ) : Jet L := fun j => if i = j then a else 0

theorem prod_spike (a : Jet L) (b : ℂ) {i j : Fin L} (h : j ≤ i) :
    prod a (spike i b) j =
      if i = j then a ⟨0,by omega⟩ * b else 0 := by
  unfold prod
  rw [Finset.sum_eq_single (0,j.val)]
  · simp only [atCoeff,dite_eq_left (show 0 < L by omega),dite_eq_left j.isLt,spike]
    split <;> simp
  · intro p hp hne
    have he := Finset.mem_antidiagonal.mp hp
    have hne' : i ≠ (⟨p.2,by omega⟩ : Fin L) := by
      intro hi
      have hei : i.val = p.2 := congrArg Fin.val hi
      apply hne
      ext <;> simp only <;> omega
    simp only [atCoeff,dite_eq_left (show p.2 < L by omega),spike,ite_eq_right hne',mul_zero]
  · simp

def driftPulse (d t : ℝ) (H : ℂ → Col L m) (i : Fin L) (z : ℂ) : Col L m :=
  fun k _ => pulse t d z.re (H z.re k i)

theorem driftPulse_cont {H : ℂ → Col L m} (hc : Continuous H) (d t i) :
    Continuous (driftPulse d t H i) := by
  unfold driftPulse pulse
  fun_prop

theorem driftPulse_star (H : ℂ → Col L m) (d t i z) :
    driftPulse d t H i (conj z) = star (driftPulse d t H i z) := by
  funext k j
  exact (star_pulse t d z.re (H z.re k i)).symm

def pulseJet (i : Fin L) (t d : ℝ) (z : ℂ) := spike i (scalar t d z.re)

theorem pulseJet_cont (i : Fin L) (t d : ℝ) : Continuous (pulseJet i t d) := by
  apply continuous_pi
  intro j
  simp only [pulseJet,spike]
  unfold scalar
  split <;> fun_prop

theorem pulse_tiny {H : ℂ → Col L m} (hk : IsCompact Z) (hh : Continuous H)
    (i : Fin L) (he : 0 < ε) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ t, ∀ z ∈ Z, ‖driftPulse d t H i z‖ < ε := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (hh.comp (Complex.continuous_ofReal.comp Complex.continuous_re)).continuousOn
  let d := ε / (2*|C|+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd.ne',fun t z hz => (pi_norm_lt_iff he).mpr fun j =>
    (pi_norm_lt_iff he).mpr fun k => ?_⟩
  have h1 : ‖H z.re j i‖ ≤ C :=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (hC z hz))
  refine (pulse_le t d z.re (H z.re j i)).trans_lt ?_
  rw [abs_of_pos hd]
  exact (mul_lt_mul_of_pos_left (by linarith [le_abs_self C] :
    ‖H z.re j i‖ + ‖H z.re j i‖ < 2*|C|+1) hd).trans_eq (div_mul_cancel₀ _ (by positivity))

def axis (Z : Set ℂ) : Set Z := {z : Z | z.val.im = 0}

theorem axis_closed (Z : Set ℂ) : IsClosed (axis Z) :=
  isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const

def mix (v : Col L m) (A : Pol m) (c : ℂ → Jet L) (z : ℂ) :=
  jets L A z + times v (c z)

def axisReq (i : Fin L) (y : Dir ρ Z L m) (H : C(Z,Col L m)) (ε : ℝ) :=
  ∃ (A : Pol m) (c : ℂ → Jet L), Continuous c ∧ ∀ z ∈ axis Z,
    ∀ k (j : Fin L), j ≤ i →
      ‖mix (y.val z) A c z k j - (if i = j then H z k i else 0)‖ < ε


variable [CompactSpace Z]

theorem axis_dense (i : Fin L) (H : C(Z,Col L m)) (he : 0 < ε) :
    Dense {y : Dir ρ Z L m | axisReq i y H ε} := by
  have hk : IsCompact Z := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨h,hc,hh⟩ := ext_col hk.isClosed.isClosedEmbedding_subtypeVal H.continuous
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  let J := Icc (-|R|) |R|
  have hj : ∀ z : Z, z.val.re ∈ J := by
    intro z
    exact abs_le.mp ((Complex.abs_re_le_norm z.val).trans
      ((mem_closedBall_zero_iff.mp (hR z.2)).trans (le_abs_self _)))
  intro y
  apply Metric.mem_closure_iff.mpr
  intro δ hd
  obtain ⟨v,hv,hv'⟩ := ext_col hk.isClosed.isClosedEmbedding_subtypeVal y.val.continuous
  obtain ⟨d,hd',hdh⟩ := pulse_tiny hk hc i hd
  have ht := eventually_all.mpr fun k : Fin m => oscillatory_cancel
    (J := J) isCompact_Icc (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
    (((continuous_apply i).comp ((continuous_apply k).comp hc)).comp Complex.continuous_ofReal)
    (((continuous_apply (⟨0,Nat.zero_lt_of_lt i.isLt⟩ : Fin L)).comp
      ((continuous_apply k).comp hv)).comp Complex.continuous_ofReal) hd' i he
  obtain ⟨t,ht⟩ := ht.exists
  choose A hA hA' using ht
  let w : C(Z,Col L m) := ⟨_,(driftPulse_cont hc d t i).comp continuous_subtype_val⟩
  have hy : y.val + w ∈ directions ρ Z L m := by
    intro h z z' e
    rw [ContinuousMap.add_apply,ContinuousMap.add_apply,star_add,y.2 h z z' e]
    change _ + driftPulse d t _ _ z'.val = _
    rw [e,driftPulse_star]
    rfl
  let y' : Dir ρ Z L m := ⟨_,hy⟩
  refine ⟨y',⟨A,pulseJet i t d,pulseJet_cont _ _ _,fun z hz k j hj' => ?_⟩,
    (Dir.dist_lt y y' hd).mpr fun z => ?_⟩
  · have hzr : (z.val.re:ℂ) = z.val := by
      simpa [show z.val.im = 0 from hz] using Complex.re_add_im z.val
    simp only [mix,Pi.add_apply,times,pulseJet,prod_spike _ _ hj',jets]
    rcases eq_or_lt_of_le hj' with h'|h'
    · subst j
      have h1 := hA k z.val.re (hj z)
      simp only [Function.comp_apply,hzr,hv' z,hh z] at h1
      simp only [ite_true,y',ContinuousMap.add_apply,Pi.add_apply,w,ContinuousMap.coe_mk,
        Function.comp_apply,driftPulse,hzr,hh z]
      exact h1
    · simp only [ite_eq_right h'.ne',add_zero,sub_zero]
      have h1 := hA' k j h' z.val.re (hj z)
      rwa [hzr] at h1
  · change dist (y.val z) (y.val z + w z) < δ
    rw [dist_self_add_right]
    exact hdh t z z.2


theorem axis_open (i : Fin L) (H : C(Z,Col L m)) :
    IsOpen {y : Dir ρ Z L m | axisReq i y H ε} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨A,c,hc,h⟩ := hy
  have ht : ∀ᶠ y' : Dir ρ Z L m in 𝓝 y, ∀ k (j : Fin L),
      j ≤ i → ∀ z ∈ axis Z,
        ‖mix (y'.val z) A c z k j - (if i = j then H z k i else 0)‖ < ε := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
    by_cases hj : j ≤ i
    · simp only [hj,true_implies]
      apply compact_eventually (axis_closed Z).isCompact
      intro z _
      let F (p : Dir ρ Z L m × Z) := mix (p.1.val p.2) A c p.2
      have hf : Continuous F := ((jets_cont _ A).comp
          (continuous_subtype_val.comp continuous_snd)).add
        (times_cont_on Dir.eval_cont (hc.comp (continuous_subtype_val.comp continuous_snd)))
      have hg : Continuous fun p : Dir ρ Z L m × Z =>
          if i = j then H p.2 k i else 0 := by split <;> fun_prop
      have hp := ((((continuous_apply j).comp ((continuous_apply k).comp hf)).sub hg).norm)
      rename_i hz
      have hh := hp.continuousAt.eventually (gt_mem_nhds (a := ε)
        (b := ‖F (y,z) k j - (if i = j then H z k i else 0)‖) (h z hz k j hj))
      rw [nhds_prod_eq] at hh
      exact hh.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    · simp [hj]
  exact ht.mono fun _ hu => ⟨A,c,hc,fun z hz k j hj => hu k j hj z hz⟩

theorem axis_generic :
    ∀ᶠ y : Dir ρ Z L m in residual _, ∀ i H ε, 0 < ε → axisReq i y H ε := by
  refine eventually_countable_forall.mpr fun i => generic_requests
    (fun _ _ _ => axis_open _ _) (fun _ _ he => axis_dense _ _ he) ?_
  rintro y H H' ε δ hd he ⟨A,c,hc,h⟩
  refine ⟨A,c,hc,fun z hz k j hj => ?_⟩
  have hi := h z hz k j hj
  by_cases h' : i = j
  · simp only [h',ite_true] at hi ⊢
    have h1 := (norm_le_pi_norm (H z-H' z) k).trans ((H-H').norm_coe_le_norm z)
    have h2 := (norm_le_pi_norm ((H z-H' z) k) j).trans h1
    rw [← dist_eq_norm] at h2
    simp only [Pi.sub_apply] at h2
    rw [norm_sub_rev] at hi ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ (H' z k j) _).trans_lt
      ((add_le_add h2 hi.le).trans_lt he)
  · simp only [ite_eq_right h'] at hi ⊢
    exact hi.trans ((le_add_of_nonneg_left dist_nonneg).trans_lt he)

end Trunc
end Ensemble

