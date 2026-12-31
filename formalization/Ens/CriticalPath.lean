module

public import Ens.SmallLead

/-! Connecting feasible semisimple directions within a controlled larger ball. -/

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

open unitInterval
variable {a₁ a₂ : Scalars m} {u₁ u₂ : Col 1 m}

def buffer (m : ℕ) : ℝ := 6*((m:ℝ)+1)

theorem buffer_ge (m) : 1 ≤ buffer m := by unfold buffer; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem buffer_pos (m) : 0 < buffer m := zero_lt_one.trans_le (buffer_ge m)

theorem segment_lower (ha : ‖a₁‖ = 1) (hb : ‖a₂‖ = 1) (hi : a₁ i = 1)
    (h : 0 ≤ (a₂ i).re) (t : I) : (1:ℝ)/3 ≤ ‖base a₁ a₂ t‖ := by
  have ht := t.property.1
  have ht' := t.property.2
  have h₁ : 1 - (t:ℝ) ≤ ‖base a₁ a₂ t‖ := by
    refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_le_pi_norm (base a₁ a₂ t) i))
    simp only [base,Pi.add_apply,Pi.smul_apply,hi,Complex.add_re,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re]
    linarith [mul_nonneg ht h]
  have h₂ : (t:ℝ) ≤ ‖base a₁ a₂ t‖ + (1-t) := by
    have h₂ := norm_sub_le (base a₁ a₂ t) ((1-(t:ℝ)) • a₁)
    rwa [show base a₁ a₂ t - _ = (t:ℝ) • a₂ from add_sub_cancel_left _ _,norm_smul,
      norm_smul,ha,hb,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr ht'),mul_one,mul_one] at h₂
  linarith

omit [CompactSpace X] in
theorem real_mix_base (a b : Scalars m) (t : I) (B : Tuple X n m) :
    mix B (base a b t) = ((1-(t:ℝ) : ℝ) : ℂ) • mix B a + ((t:ℝ):ℂ) • mix B b := by
  unfold base
  rw [← Complex.coe_smul _ a,← Complex.coe_smul _ b,map_add,map_smul,map_smul]

theorem lead_base (u v : Col 1 m) (t : I) :
    lead (base u v t) = base (lead u) (lead v) t := rfl

theorem segment_choice (he : 0 < ε) (hu : Choice D Γ B ε z u₁)
    (hv : Choice D Γ B ε z u₂) (ha : ‖lead u₁‖ = 1) (hb : ‖lead u₂‖ = 1)
    (hi : lead u₁ i = 1) (h : 0 ≤ (lead u₂ i).re) (t : I) :
    Choice D Γ B (buffer m * ε) z (base u₁ u₂ t) := by
  have hl : (1:ℝ)/3 ≤ ‖lead (base u₁ u₂ t)‖ := segment_lower ha hb hi h t
  obtain ⟨j,hj⟩ := max_coord (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl))
  have hn : lead (base u₁ u₂ t) j ≠ 0 := norm_pos_iff.mp
    (by rw [hj]; exact lt_of_lt_of_le (by norm_num) hl)
  apply pivot_choice hn
  have ht := t.property.1
  have ht' := t.property.2
  have hc : ‖((1-(t:ℝ):ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht')]
    linarith
  have hd : ‖((t:ℝ):ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]; exact ht'
  rw [hj,lead_base,real_mix_base]
  apply (((hu.leading ha he).smul hc).add ((hv.leading hb he).smul hd)).mono
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (mul_pos (buffer_pos m) he).le)
  unfold buffer
  exact le_of_eq (by ring)

theorem wide_path (he : 0 < ε) (hu : Choice D Γ B ε z u₁) (hv : Choice D Γ B ε z u₂) :
    Connects True {u : Col 1 m | Choice D Γ B (buffer m * ε) z u} u₁ u₂ := by
  obtain ⟨c,i,hc,hc',hi⟩ := orient_first hu.1
  obtain ⟨d,hd,hd',hi'⟩ := orient_second hv.1 i
  let f : C(I,Col 1 m) := ⟨fun t => c⁻¹ • base (c • u₁) (d • u₂) t,
    by unfold base; fun_prop⟩
  refine ⟨c⁻¹*d,f,⟨mul_ne_zero (inv_ne_zero hc) hd,fun h => (h trivial).elim⟩,?_,?_,
    fun t => ?_⟩
  · simp [f,hc]
  · simp [f,mul_smul]
  · exact (segment_choice he (hu.scale hc) (hv.scale hd)
      (by rw [map_smul]; exact hc') (by rw [map_smul]; exact hd')
      (i := i) (by rw [map_smul]; exact hi) (by rw [map_smul]; exact hi') t).scale
        (inv_ne_zero hc)

end Primary
end Ensemble

