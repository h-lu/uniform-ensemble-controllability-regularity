module

public import Ens.Cone
public import Ens.KernelDiff

/-! Integrability, translation and vanishing of the two radial error integrals. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology OAI.CrouzeixHilbert
open scoped ComplexConjugate Real
variable {K : Set ℂ} [CompactSpace K] {a b c w z : ℂ} {δ : ℝ}

variable {R : ℝ}

theorem inv_local : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
  simpa only [show ck 0 0 = fun z => z⁻¹ from funext ck_zero] using ck_local 0 0

theorem area_translate {f : ℂ → ℝ} (hf : IntegrableOn f (closedBall 0 (R+R)))
    (hn : ∀ x, 0 ≤ f x) (hz : z ∈ closedBall 0 R) :
    ∫ w in closedBall 0 R, f (w-z) ≤ ∫ x in closedBall 0 (R+R), f x := by
  have hp := measurePreserving_sub_right (volume : Measure ℂ) z
  have he : MeasurableEmbedding (fun w : ℂ => w-z) := (MeasurableEquiv.subRight z).measurableEmbedding
  rw [← hp.setIntegral_preimage_emb he f]
  refine setIntegral_mono_set ((hp.integrableOn_comp_preimage he).mpr hf)
    (ae_of_all _ fun x => hn _) (ae_of_all _ fun w hw => ?_)
  change w-z ∈ closedBall 0 (R+R)
  rw [mem_closedBall,dist_zero_right] at hw hz ⊢
  exact (norm_sub_le _ _).trans (add_le_add hw hz)

theorem cutErr_le_inv (hδ : 0 < δ) (hz : z ≠ 0) : cutErr δ z ≤ ‖z‖⁻¹ := by
  have h := norm_pos_iff.mpr hz
  rw [cutErr,← one_div,div_le_div_iff₀ (by positivity) h,one_mul,sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) h.le (by positivity)

def cutDiff (δ : ℝ) (x : ℂ) := ‖cutInv δ x - x⁻¹‖

theorem diff_integrable (R : ℝ) (hδ : 0 < δ) : IntegrableOn (cutDiff δ) (closedBall 0 R) :=
  (((cutInv_cont hδ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).sub
    (inv_local.integrableOn_isCompact (isCompact_closedBall _ _))).norm

theorem vanish_cutErr (R : ℝ) :
    Tendsto (fun δ => ∫ x in closedBall 0 R, cutErr δ x) (𝓝[>] 0) (𝓝 0) := by
  have hh : ∀ᵐ x : ℂ ∂volume.restrict (closedBall 0 R), x ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hi := (inv_local.integrableOn_isCompact (isCompact_closedBall 0 R)).norm
  have ht := tendsto_integral_filter_of_dominated_convergence (F := cutErr)
    (l := 𝓝[>] 0) (f := fun _ => (0:ℝ)) (μ := volume.restrict (closedBall 0 R))
    (fun x : ℂ => ‖x⁻¹‖)
    (Eventually.mono (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin) fun δ hδ => (cutErr_cont hδ).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      filter_upwards [hh] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (cutErr_nonneg hδ _),norm_inv]
      exact cutErr_le_inv hδ hx)
    hi (by
      filter_upwards [hh] with x hx
      have he : (fun δ => cutErr δ x) =ᶠ[𝓝[>] 0] fun δ => δ / ‖x‖^2 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hx))] with δ hδ
        simp [cutErr,max_eq_right (le_of_lt hδ)]
      apply Tendsto.congr' he.symm
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) ((tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ))).div_const (‖x‖^2))))
  simpa using ht

theorem vanish_cutDiff (R : ℝ) :
    Tendsto (fun δ => ∫ x in closedBall 0 R, cutDiff δ x) (𝓝[>] 0) (𝓝 0) := by
  have hi := (inv_local.integrableOn_isCompact (isCompact_closedBall 0 R)).norm
  have ht := tendsto_integral_filter_of_dominated_convergence (F := cutDiff)
    (l := 𝓝[>] 0) (f := fun _ => (0:ℝ)) (μ := volume.restrict (closedBall 0 R))
    (fun x : ℂ => 2 * ‖x⁻¹‖)
    (Eventually.mono (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin) fun δ hδ => (diff_integrable R hδ).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine ae_of_all _ fun x => ?_
      rw [cutDiff,norm_norm,norm_inv]
      exact (cutInv_error hδ x).trans (by split_ifs <;> first | exact le_rfl | positivity))
    (hi.const_mul 2) (by
      refine ae_restrict_of_ae ?_
      have hx : ∀ᵐ x : ℂ, x ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hx] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (norm_pos_iff.mpr hx))] with δ hδ hd
      rw [cutDiff,cutInv_far hδ (le_of_lt hd),sub_self,norm_zero])
  simpa using ht

end Ensemble

