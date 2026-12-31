module

public import Ens.AreaError
public import Ens.Parts

/-! Approximation of the Cauchy transform of area data that vanish on the interior. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology OAI.CrouzeixHilbert
open scoped ComplexConjugate Real
variable {K : Set ℂ} [CompactSpace K] {a b c w z : ℂ} {δ : ℝ}

variable {g : ℂ → ℂ} {M R : ℝ}

def cutField (K : Set ℂ) (hδ : 0 < δ) (g : ℂ → ℂ) (w : ℂ) : C(K,ℂ) :=
  ⟨fun z => g w * cutInv δ (w-z),continuous_const.mul
    ((cutInv_cont hδ).comp (continuous_const.sub continuous_subtype_val))⟩

def errField (K : Set ℂ) (hδ : 0 < δ) (M : ℝ) (w : ℂ) : C(K,ℝ) :=
  ⟨fun z => 150000*M * cutErr δ (w-z),continuous_const.mul
    ((cutErr_cont hδ).comp (continuous_const.sub continuous_subtype_val))⟩

theorem cutField_cont (K : Set ℂ) (hδ : 0 < δ) (hg : Continuous g) :
    Continuous (cutField K hδ g) :=
  ContinuousMap.continuous_of_continuous_uncurry _ ((hg.comp continuous_fst).mul
    ((cutInv_cont hδ).comp (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))))

theorem errField_cont (K : Set ℂ) (hδ : 0 < δ) (M : ℝ) :
    Continuous (errField K hδ M) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_const.mul
    ((cutErr_cont hδ).comp (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))))

theorem cutField_cone (hne : K.Nonempty) (hk : IsConnected Kᶜ) (hδ : 0 < δ)
    (h0 : EqOn g 0 (interior K)) (hM : ∀ w, ‖g w‖ ≤ M) (w : ℂ) :
    (cutField K hδ g w,errField K hδ M w) ∈ coneP K := by
  have hm := (norm_nonneg _).trans (hM w)
  by_cases hw : w ∈ interior K
  · refine ⟨0,(polyAlg K).zero_mem,fun z => ?_⟩
    change ‖g w * cutInv δ (w-z) - 0‖ ≤ 150000*M * cutErr δ (w-z)
    rw [h0 hw,Pi.zero_apply,zero_mul,sub_zero,norm_zero]
    exact mul_nonneg (by positivity) (cutErr_nonneg hδ _)
  obtain ⟨P,hP,h⟩ := cut_proxy hne hk w hw hδ
  refine ⟨g w • P,(polyAlg K).smul_mem hP _,fun z => ?_⟩
  change ‖g w * cutInv δ (w-z) - g w * P z‖ ≤ 150000*M * cutErr δ (w-z)
  rw [← mul_sub,norm_mul,mul_comm 150000 M,mul_assoc]
  exact mul_le_mul (hM w) (h z) (norm_nonneg _) hm

theorem cut_area_estimate (hne : K.Nonempty) (hk : IsConnected Kᶜ) (hδ : 0 < δ)
    (hg : Continuous g) (h0 : EqOn g 0 (interior K)) (hM : ∀ w, ‖g w‖ ≤ M)
    (hR : 0 < R) (hK : K ⊆ closedBall 0 R) :
    infDist (∫ w in closedBall 0 R, cutField K hδ g w) (polyAlg K) ≤
      150000*M * ∫ x in closedBall 0 (R+R), cutErr δ x := by
  have ht : volume (closedBall (0:ℂ) R) ≠ 0 := (measure_closedBall_pos _ _ hR).ne'
  have hi := (cutField_cont K hδ hg).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 R)
  have hj := (errField_cont K hδ M).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 R)
  have hm := (norm_nonneg _).trans (hM 0)
  have hn : 0 ≤ ∫ x in closedBall 0 (R+R), cutErr δ x :=
    integral_nonneg (cutErr_nonneg hδ)
  refine (coneP_integral ht (measure_closedBall_lt_top.ne) hi hj
    (cutField_cone hne hk hδ h0 hM)).trans ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  rw [ContinuousMap.integral_apply hj]
  change ‖∫ w in closedBall (0:ℂ) R, 150000*M * cutErr δ (w-z)‖ ≤ _
  rw [integral_const_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg (fun w => cutErr_nonneg hδ _)))]
  exact mul_le_mul_of_nonneg_left (area_translate
    ((cutErr_cont hδ).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (cutErr_nonneg hδ) (hK z.property)) (by positivity)


theorem inverse_integrable (hg : Continuous g) (hs : HasCompactSupport g) (z : ℂ) :
    Integrable (fun w => g w * (w-z)⁻¹) volume := by
  refine (cTransform_integrable 0 0 hg hs z).neg.congr (ae_of_all _ fun w => ?_)
  change -(ck 0 0 (z-w) * g w) = g w * (w-z)⁻¹
  rw [ck_zero,← neg_sub z w,inv_neg,mul_neg,mul_comm]

theorem distance_cut_area (hδ : 0 < δ) (hg : Continuous g)
    (hM : ∀ w, ‖g w‖ ≤ M) (hK : K ⊆ closedBall 0 R) (hs : tsupport g ⊆ closedBall 0 R)
    (F : C(K,ℂ)) (hf : ∀ z : K, F z = ∫ w, g w * (w-z)⁻¹) :
    dist F (∫ w in closedBall 0 R, cutField K hδ g w) ≤
      M * ∫ x in closedBall 0 (R+R), cutDiff δ x := by
  have hi := (cutField_cont K hδ hg).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 R)
  have hm := (norm_nonneg _).trans (hM 0)
  have hn : 0 ≤ ∫ x in closedBall 0 (R+R), cutDiff δ x :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [dist_comm,dist_eq_norm,ContinuousMap.norm_le _ (by positivity)]
  intro z
  have hc : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have he : (∫ w in closedBall (0:ℂ) R, g w * (w-z)⁻¹) = ∫ w, g w * (w-z)⁻¹ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      rw [image_eq_zero_of_notMem_tsupport (f := g) (fun hx => hw (hs hx)),zero_mul]
  have hj : IntegrableOn (fun w => g w * cutInv δ (w-z)) (closedBall 0 R) volume :=
    (hg.mul ((cutInv_cont hδ).comp (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [ContinuousMap.sub_apply,ContinuousMap.integral_apply hi,hf,← he]
  change ‖(∫ w in closedBall 0 R, g w * cutInv δ (w-z)) - _‖ ≤ _
  rw [← integral_sub hj (inverse_integrable hg hc z).integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he' : MeasurableEmbedding (fun w : ℂ => w-z) := (MeasurableEquiv.subRight z.val).measurableEmbedding
  have h3 := ((measurePreserving_sub_right (volume : Measure ℂ) z.val).integrableOn_comp_preimage
    he').mpr (inv_local.integrableOn_isCompact (isCompact_closedBall 0 (R+R)))
  have h4 : IntegrableOn (fun w => (w-z.val)⁻¹) (closedBall 0 R) volume := by
    apply h3.mono_set
    intro w hw
    have hz := hK z.property
    change w-z.val ∈ closedBall 0 (R+R)
    rw [mem_closedBall,dist_zero_right] at hw hz ⊢
    exact (norm_sub_le _ _).trans (add_le_add hw hz)
  have hj' : IntegrableOn (fun w => cutDiff δ (w-z)) (closedBall 0 R) volume :=
    (((cutInv_cont hδ).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R) |>.sub
        h4).norm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (area_translate (diff_integrable _ hδ) (fun _ => norm_nonneg _) (hK z.property)) hm)
  rw [← integral_const_mul]
  refine integral_mono (hj.sub (inverse_integrable hg hc z).integrableOn).norm
    (hj'.const_mul _) (fun w => ?_)
  simp only [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _)


theorem area_in_polyAlg (hne : K.Nonempty) (hk : IsConnected Kᶜ)
    (hg : Continuous g) (hs : HasCompactSupport g) (h0 : EqOn g 0 (interior K))
    (F : C(K,ℂ)) (hf : ∀ z : K, F z = ∫ w, g w * (w-z)⁻¹) :
    F ∈ polyAlg K := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨r,hr⟩ := (hc.union hs.isCompact).isBounded.subset_closedBall 0
  let R := |r|+1
  have hR : 0 < R := by unfold R; positivity
  have ht := hr.trans (closedBall_subset_closedBall (show r ≤ R by
    unfold R; linarith [le_abs_self r]))
  have hK := subset_union_left.trans ht
  have hs' := subset_union_right.trans ht
  obtain ⟨m,hm⟩ := hs.isCompact.exists_bound_of_continuousOn hg.continuousOn
  have hM (w : ℂ) : ‖g w‖ ≤ |m| := by
    by_cases hw : w ∈ tsupport g
    · exact (hm w hw).trans (le_abs_self m)
    rw [image_eq_zero_of_notMem_tsupport hw,norm_zero]
    exact abs_nonneg _
  have hu := ((vanish_cutErr (R+R)).const_mul (150000*|m|)).add
    ((vanish_cutDiff (R+R)).const_mul |m|)
  rw [mul_zero,mul_zero,add_zero] at hu
  have h1 : infDist F (polyAlg K) ≤ 0 := by
    apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact infDist_le_infDist_add_dist.trans (add_le_add
      (cut_area_estimate hne hk hδ hg h0 hM hR hK)
      (distance_cut_area hδ hg hM hK hs' F hf))
  exact (polynomialFunctions K).isClosed_topologicalClosure.closure_subset
    ((mem_closure_iff_infDist_zero ⟨0,(polyAlg K).zero_mem⟩).mpr (le_antisymm h1 infDist_nonneg))

end Ensemble

