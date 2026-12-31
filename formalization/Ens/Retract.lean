module

public import Ens.Transport

/-! Extending nonzero boundary vectors with a permitted multiplier. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

variable {T : Type*} [MetricSpace T] {K : Type} [RCLike K]
  {k m n d j : ℕ} {ε δ : ℝ}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]

structure Side (S H : Set T) : Prop where
  closed : IsClosed S
  subset : H ⊆ S
  retract : ∃ r : C(T,T), (∀ t, r t ∈ H) ∧ EqOn r id H

theorem side_I : Side ends {(0:I)} :=
  ⟨ends_finite.isClosed,singleton_subset_iff.mpr zero_in_ends,
    ContinuousMap.const _ 0,fun _ => rfl,fun _ h => Eq.symm h⟩

def sides : Set Box := {p | p.1 ∈ ends ∨ p.2 = 0}

def trim (r : ℝ) : I := projIcc 0 1 zero_le_one r

@[simp] theorem trim_val (s : I) : trim s = s := projIcc_of_mem _ s.property

theorem trim_left {x : ℝ} (h : x ≤ 0) : trim x = 0 := projIcc_of_le_left _ h
theorem trim_right {x : ℝ} (h : 1 ≤ x) : trim x = 1 := projIcc_of_right_le _ h

theorem side_box : Side rim sides := by
  let u (p : Box) := (p.1 : ℝ) + (2*(p.1 : ℝ)-1) * p.2
  let F (x : ℝ) := (trim x,trim (max (-x) (x-1)))
  have hu : Continuous u := by unfold u; fun_prop
  have hF : Continuous F := continuous_projIcc.prodMk
    (continuous_projIcc.comp (continuous_id.neg.max (continuous_id.sub continuous_const)))
  refine ⟨rim_closed,fun p hp => ?_,⟨F ∘ u,hF.comp hu⟩,fun p => ?_,fun p hp => ?_⟩
  · rcases hp with h|h
    · exact Or.inl h
    exact Or.inr (show p.2 ∈ ends by rw [h]; exact zero_in_ends)
  · change trim (u p) ∈ ends ∨ trim (max (-(u p)) (u p-1)) = 0
    by_cases h : u p ≤ 0
    · exact Or.inl (by rw [trim_left h]; exact zero_in_ends)
    by_cases h' : 1 ≤ u p
    · exact Or.inl (by rw [trim_right h']; exact one_in_ends)
    exact Or.inr (trim_left (max_le (by linarith) (by linarith)))
  · obtain ⟨s,t⟩ := p
    change F (u (s,t)) = (s,t)
    change (s = 0 ∨ s = 1) ∨ t = 0 at hp
    have hl := s.property.1
    have hr := s.property.2
    have ht := t.property.1
    rcases hp with (rfl|rfl)|rfl
    · rw [show u (0,t) = -(t:ℝ) by simp [u]]
      unfold F
      rw [trim_left (neg_nonpos.mpr ht),neg_neg,max_eq_left (by linarith),trim_val]
    · rw [show u (1,t) = 1+(t:ℝ) by norm_num [u]]
      unfold F
      rw [trim_right (by linarith),max_eq_right (by linarith),add_sub_cancel_left,trim_val]
    · rw [show u (s,0) = (s:ℝ) by simp [u]]
      unfold F
      rw [trim_val,trim_left (max_le (by linarith) (by linarith))]

variable {S H : Set T} [CompactSpace T] [FiniteDimensional K E]

theorem Side.extend (h : Side S H) (ht : Fits T d) (hd : d ≤ finrank ℝ K)
    (hE : 0 < finrank K E) (f : C(T,E)) (hf : ∀ t ∈ S, f t ≠ 0) :
    ∃ (g : C(T,E)) (c : T → K), ContinuousOn c S ∧ (∀ t ∈ H, c t = 1) ∧
      (∀ t ∈ S, c t ≠ 0 ∧ g t = c t • f t) ∧ ∀ t, g t ≠ 0 := by
  by_cases h₁ : finrank K E = 1
  · let e : E ≃L[K] K := ContinuousLinearEquiv.ofFinrankEq (h₁.trans (finrank_self K).symm)
    have hn t ht : e (f t) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (hf t ht)
    obtain ⟨r,hr,hr'⟩ := h.retract
    refine ⟨f.comp r,fun t => e (f (r t)) / e (f t),
      (e.continuous.comp (f.comp r).continuous).continuousOn.div
        (e.continuous.comp f.continuous).continuousOn hn,fun t h' => ?_,
      fun t h' => ⟨div_ne_zero (hn _ (h.subset (hr _))) (hn _ h'),?_⟩,
      fun t => hf _ (h.subset (hr t))⟩
    · simp only [show r t = t from hr' h',div_self (hn t (h.subset h'))]
    · apply e.injective
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (hn _ h')]
      rfl
  let := NormedSpace.restrictScalars ℝ K E
  let := IsScalarTower.restrictScalars ℝ K E
  let := FiniteDimensional.trans ℝ K E
  have hthin : ThinBy d ({0} : Set E) := by
    refine ⟨0,⊥,?_,by simp⟩
    rw [← finrank_mul_finrank ℝ K E,finrank_bot,add_zero]
    have hpos := finrank_pos (R := ℝ) (M := K)
    exact hd.trans_lt (by simpa using mul_lt_mul_of_pos_left (show 1 < finrank K E by omega) hpos)
  obtain ⟨g,hg,hg'⟩ := (hthin.canMove ht).relative isClosed_singleton.isOpen_compl
    h.closed.isCompact f (fun t ht => hf t ht) zero_lt_one
  exact ⟨g,fun _ => 1,continuousOn_const,fun _ _ => rfl,
    fun _ h => ⟨one_ne_zero,by rw [one_smul,hg h]⟩,fun t => (hg' t).1⟩

end Selection
end Ensemble

