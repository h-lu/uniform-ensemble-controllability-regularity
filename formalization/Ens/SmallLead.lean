module

public import Ens.StrictPaths

/-! Semisimple relations from small leading residuals. -/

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

variable {a₁ a₂ : Scalars m} {u₁ u₂ : Col 1 m}

theorem pivot_choice (hi : lead u₁ i ≠ 0)
    (ha : Near (slice D Γ z 1) (mix B (lead u₁)) (‖lead u₁ i‖*ε)) :
    Choice D Γ B ε z u₁ := by
  obtain ⟨f,hf,he⟩ := ha
  let D₀ : Tuple X n m := Pi.single i ((lead u₁ i)⁻¹ • f)
  have hm : mix D₀ (lead u₁) = f := by
    rw [mix_apply,Finset.sum_eq_single i]
    · simp [D₀,hi]
    · intro j _ hj
      simp only [D₀,Pi.single_eq_of_ne hj]
      exact smul_zero (lead u₁ j) |>.trans (rfl : (0:C(X,V n)) = 0)
    · simp
  refine ⟨fun hn => hi (congrFun hn i),B-D₀,?_,?_⟩
  · rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    unfold D₀
    rw [Pi.norm_single,norm_smul,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr hi)]
    exact hf
  · apply SModEq.zero.mp
    apply (appJ_lead D Γ z (B-D₀) u₁).trans
    rw [mix_sub,hm]
    exact SModEq.zero.mpr (SModEq.sub_mem.mp he)

theorem choice_off_stiff (he : 0 < ε) (h : z ∉ stiff D B ε⁻¹) (Γ : Set (X × ℂ)) :
    ∃ u : Col 1 m, Choice D Γ B ε z u := by
  unfold stiff at h
  simp only [mem_ofPred_eq,not_forall,not_le] at h
  obtain ⟨a,f,i,hi⟩ := h
  have hi' : a i ≠ 0 := norm_pos_iff.mp ((mul_nonneg (inv_nonneg.mpr he.le)
    (norm_nonneg _)).trans_lt hi)
  refine ⟨flat 1 a,pivot_choice (i := i) (by rw [lead_flat]; exact hi') ?_⟩
  rw [lead_flat]
  refine ⟨mix B a + move D z f,?_,?_⟩
  · rw [mul_comm]
    exact (inv_mul_lt_iff₀ he).mp hi
  rw [SModEq.sub_mem,sub_add_cancel_left]
  exact Submodule.neg_mem _ (move_mem D z f Γ)

theorem Choice.leading (h : Choice D Γ B ε z u₁) (hu : ‖lead u₁‖ = 1) (he : 0 < ε) :
    Near (slice D Γ z 1) (mix B (lead u₁)) (((m:ℝ)+1)*ε) := by
  obtain ⟨_,A,hA,ha⟩ := h
  refine ⟨mix (B-A) (lead u₁),(mix_bound _ _).trans_lt ?_,?_⟩
  · rw [hu,one_mul,← dist_eq_norm,dist_comm]
    exact (mul_le_mul_of_nonneg_left hA.le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one _) he)
  rw [mix_sub,SModEq.sub_mem,sub_sub_cancel]
  exact SModEq.zero.mp ((appJ_lead D Γ z A u₁).symm.trans (SModEq.zero.mpr ha))

theorem max_coord (ha : a₁ ≠ 0) : ∃ i, ‖a₁ i‖ = ‖a₁‖ := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp ha
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => ‖a₁ i‖) ⟨i,Finset.mem_univ _⟩
  exact ⟨j,(norm_le_pi_norm _ _).antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ _))⟩

theorem orient_first (ha : a₁ ≠ 0) :
    ∃ (c : ℂ) (i : Fin m), c ≠ 0 ∧ ‖c • a₁‖ = 1 ∧ (c • a₁) i = 1 := by
  obtain ⟨i,hi⟩ := max_coord ha
  have hn := norm_pos_iff.mpr ha
  have hne : a₁ i ≠ 0 := norm_pos_iff.mp (by rwa [hi])
  exact ⟨(a₁ i)⁻¹,i,inv_ne_zero hne,by rw [norm_smul,norm_inv,hi,inv_mul_cancel₀ hn.ne'],
    inv_mul_cancel₀ hne⟩

theorem orient_second (ha : a₁ ≠ 0) (i : Fin m) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • a₁‖ = 1 ∧ 0 ≤ ((c • a₁) i).re := by
  obtain ⟨c,_,hc,hc',_⟩ := orient_first ha
  rcases le_total 0 ((c • a₁) i).re with h|h
  · exact ⟨c,hc,hc',h⟩
  exact ⟨-c,neg_ne_zero.mpr hc,by rw [neg_smul,norm_neg,hc'],by
    rw [neg_smul,Pi.neg_apply,Complex.neg_re]; exact neg_nonneg.mpr h⟩

end Primary
end Ensemble

