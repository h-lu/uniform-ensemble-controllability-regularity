module

public import Ens.Plateau
public import Ens.Effective

/-! Rank growth and the one-row lower bound for an arbitrary open spectral patch. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {d m j s l : ℕ} {U V : Set ℂ} {z : ℂ}

variable {F : RowField d m}

theorem SmoothRows.mono (hf : SmoothRows s F U) (hVU : V ⊆ U) :
    SmoothRows s F V := fun i b => (hf i b).mono hVU

theorem stack_strict (hd : 0 < d) (ho : IsOpen U) (hz : z ∈ U)
    (hf : SmoothRows s F U) (hj : j ≤ s) (h : LocalAreaDense F U) :
    cRank (stack F j z) < m := by
  by_contra! hm
  obtain ⟨V,hV,hVo,hVz,hr⟩ := rank_lower_patch ho hz (stack_continuous ho hf hj)
  exact no_full_stack hd hVo ⟨z,hVz⟩ (hf.mono hV) hj (h.mono hV)
    (fun w hw => hm.trans (hr w hw))

theorem stack_below_width (hd : 0 < d) (ho : IsOpen U) (hz : z ∈ U)
    (hf : SmoothRows s F U) (hj : j ≤ s) (h : LocalAreaDense F U) :
    cRank (stack F j z) + (s-j) < m := by
  suffices ∀ n, ∀ w ∈ U, ∀ k, k+n = s → cRank (stack F k w) + n < m from
    this (s-j) z hz j (by omega)
  intro n
  induction n with
  | zero =>
    intro w hw k he
    exact stack_strict hd ho hw hf (by omega) h
  | succ n ih =>
    intro w hw k he
    have hk : k < s := by omega
    obtain ⟨V,hV,hVo,hVw,hr⟩ := rank_lower_patch ho hw (stack_continuous ho hf hk.le)
    have hx : ∃ x ∈ V, cRank (stack F k x) < cRank (stack F (k+1) x) := by
      by_contra! hb
      exact no_rank_plateau hd hVo ⟨w,hVw⟩ (hf.mono hV) hk (h.mono hV) fun x hx =>
        le_antisymm (stack_rank_mono F x (Nat.le_succ k)) (hb x hx)
    obtain ⟨x,hx,hx'⟩ := hx
    have := ih x (hV hx) (k+1) (by omega)
    have := hr x hx
    omega

theorem areaNorm_le {T : Set ℂ} {f : ℂ → ℂ} {ε : ℝ} (ht : IsCompact T)
    (hf : ∀ z ∈ T, ‖f z‖ ≤ ε) : areaNorm T f ≤ ε * volume.real T := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const ht.measure_lt_top
    (fun z hz => by rw [norm_norm]; exact hf z hz)

def singleField (G : Fin m → ℂ → ℂ) : RowField 1 m := fun _ => G

theorem singleProduct (G : Fin m → ℂ → ℂ) (p : Fin m → Polynomial ℂ)
    (z : ℂ) (i : Fin 1) :
    rowProduct (singleField G) (polyCol p) i z = ∑ b, (p b).eval z * G b z :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem OneRowDense.localArea {G : Fin m → ℂ → ℂ} (h : OneRowDense U G) :
    LocalAreaDense (singleField G) U := by
  intro K hk hK f hf _ _ η hη
  have hv := measureReal_nonneg (μ := volume) (s := K)
  let ε := η / (volume.real K + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp⟩ := h K hk hK ⟨_,hf.continuous.comp continuous_subtype_val⟩ ε hε
  refine ⟨p,fun T hT ht i => ?_⟩
  have h1 (w) (hw : w ∈ T) :
      ‖(rowProduct (singleField G) (polyCol p) i - f) w‖ ≤ ε := by
    rw [Pi.sub_apply,singleProduct]
    exact (hp ⟨w,hT hw⟩).le
  refine (areaNorm_le ht h1).trans ((mul_le_mul_of_nonneg_left
    (measureReal_mono hT hK.measure_lt_top.ne) hε.le).trans ?_)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem OneRowDense.positive {G : Fin m → ℂ → ℂ} (h : OneRowDense U G) (hz : z ∈ U) :
    0 < cRank (stack (singleField G) 0 z) := by
  by_contra! he
  have he' := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he))
  obtain ⟨p,hp⟩ := h {z} (singleton_subset_iff.mpr hz) isCompact_singleton
    (ContinuousMap.const _ 1) 1 one_pos
  have ht : (∑ b, (p b).eval z * G b z) = 0 := by
    rw [← singleProduct G p z 0]
    have hh : stack (singleField G) 0 z (polyCol p z) (0,0) = 0 :=
      congrFun (DFunLike.congr_fun he' (polyCol p z)) (0,0)
    rw [stack_apply] at hh
    exact hh
  have h1 : ‖(∑ b, (p b).eval z * G b z) - 1‖ < 1 := hp ⟨z,mem_singleton _⟩
  rw [ht,zero_sub,norm_neg,norm_one] at h1
  exact lt_irrefl _ h1

theorem single_row_lower (ho : IsOpen U) (hu : U.Nonempty) {G : Fin m → ℂ → ℂ}
    (hf : ∀ b, ContDiffOn ℝ s (G b) U) (h : OneRowDense U G) : s + 2 ≤ m := by
  obtain ⟨z,hz⟩ := hu
  have := stack_below_width (d := 1) one_pos ho hz (fun _ => hf) (Nat.zero_le s) h.localArea
  have := h.positive hz
  unfold singleField at *
  omega

end Ensemble

