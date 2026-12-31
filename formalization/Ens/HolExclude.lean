module

public import Ens.HolBound
public import Mathlib.Analysis.Complex.AbsMax

/-! A local L¹ obstruction by propagation across a circle. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {d j : ℕ} {U : Set ℂ} {a : ℂ}

open scoped ContDiff

variable {W : ℂ → E →L[ℂ] StackSpace d j}

theorem compact_holbound (ho : IsOpen U) (hw : ContinuousOn W U)
    (hi : ∀ a ∈ U, Function.Injective (W a)) {K : Set ℂ} (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℂ → E) (H : Fin d → ℂ → ℂ) (η : ℝ), 0 ≤ η →
      DifferentiableOn ℂ P U → (∀ i, ContDiffOn ℝ j (H i) U) → RepresentsJets W U P H →
      (∀ T ⊆ U, IsCompact T → ∀ i, areaNorm T (H i) ≤ η) →
      ∀ x ∈ K, ‖P x‖ ≤ C * η := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ _ _ _ _ _ _ _ _ hx => hx.elim⟩
  · intro _ _ hs ih
    obtain ⟨C,hC,h⟩ := ih
    exact ⟨C,hC,fun P H η he hd hh ht ha x hx => h P H η he hd hh ht ha x (hs hx)⟩
  · intro _ _ ih1 ih2
    obtain ⟨C,hC,h⟩ := ih1
    obtain ⟨D,hD,h'⟩ := ih2
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    intro P H η he hd hh ht ha x hx
    rcases hx with hx|hx
    · exact (h P H η he hd hh ht ha x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    · exact (h' P H η he hd hh ht ha x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  · intro x hx
    obtain ⟨R,C,hR,hC,hs,h⟩ := holbound ho (hku hx) (hw.continuousAt (ho.mem_nhds (hku hx)))
      (hi _ (hku hx))
    exact ⟨closedBall x (R/2),mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (by positivity)),
      C,hC,fun P H η he hd hh ht ha =>
        h _ _ _ he hd hh ht (ha _ hs (isCompact_closedBall _ _))⟩

def SmoothProbeDense (W : ℂ → E →L[ℂ] StackSpace d j) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ U → ∀ η : ℝ, 0 < η → ∃ (P : ℂ → E) (H : Fin d → ℂ → ℂ),
      DifferentiableOn ℂ P U ∧ (∀ i, ContDiffOn ℝ j (H i) U) ∧ RepresentsJets W U P H ∧
      ∀ T ⊆ K, IsCompact T → ∀ i, areaNorm T (H i - f) ≤ η

theorem ball_area_pos {r : ℝ} (hr : 0 < r) (a : ℂ) :
    0 < volume.real (closedBall a r) :=
  ENNReal.toReal_pos ((isOpen_ball.measure_pos volume ⟨a,mem_ball_self hr⟩).trans_le
    (measure_mono ball_subset_closedBall)).ne' (isCompact_closedBall _ _).measure_lt_top.ne


/-- The holomorphic coefficients of a good approximation to a bump would have
to be small on a surrounding circle, hence also inside it. -/
theorem not_dense_injective_stack (hd : 0 < d) (ho : IsOpen U) (hu : U.Nonempty)
    (hw : ContinuousOn W U) (hi : ∀ a ∈ U, Function.Injective (W a)) :
    ¬ SmoothProbeDense W U := by
  intro h
  obtain ⟨a,ha⟩ := hu
  obtain ⟨R,hR,hU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  let K := closedBall a R
  have hk : IsCompact K := isCompact_closedBall _ _
  let V := ball a R \ closedBall a (R/4)
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  have hVk : V ⊆ K := sdiff_subset.trans ball_subset_closedBall
  have hVu := hVk.trans hU
  have hVs : sphere a (R/2) ⊆ V := by
    intro z hz
    simp only [V,mem_sdiff,mem_ball,mem_closedBall,mem_sphere.mp hz,not_le]
    constructor <;> linarith
  obtain ⟨C,hC,hc⟩ := compact_holbound hV (hw.mono hVu) (fun z hz => hi z (hVu hz))
    (isCompact_sphere _ _) hVs
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hw.mono hU)
  let D := max B 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  let T := closedBall a (R/8)
  have hT : T ⊆ K := closedBall_subset_closedBall (by linarith)
  have ht : IsCompact T := isCompact_closedBall _ _
  have hv : 0 < volume.real T := ball_area_pos (by positivity) _
  let b : ContDiffBump a := ⟨R/8,R/4,by positivity,by linarith⟩
  let f : ℂ → ℂ := fun z => b z
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hfs : tsupport f ⊆ K := by
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    by_contra hn
    have he : b.rOut ≤ dist z a := by
      change R/4 ≤ dist z a
      rw [mem_closedBall,not_le] at hn
      linarith
    exact hz (by simp only [f,b.zero_of_le_dist he,Complex.ofReal_zero])
  have hfc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) hfs
  let η := min (volume.real T / 4) ((1/2)/(D*C))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨P,H,hP,hH,he,hm⟩ := h K hU hk f hf hfc (hfs.trans hU) η hη
  have hm' (t) (h1 : t ⊆ V) (h2 : IsCompact t) (i : Fin d) : areaNorm t (H i) ≤ η := by
    refine le_trans (le_of_eq ?_) (hm _ (h1.trans hVk) h2 i)
    apply setIntegral_congr_fun h2.measurableSet
    intro z hz
    have hz' := (h1 hz).2
    rw [mem_closedBall,not_le] at hz'
    simp only [Pi.sub_apply,f,b.zero_of_le_dist hz'.le,Complex.ofReal_zero,sub_zero]
  have hcircle := hc P H η hη.le (hP.mono hVu) (fun i => (hH i).mono hVu)
    (fun z hz => he z (hVu hz)) hm'
  have hsub : closure (closedBall a (R/2)) ⊆ U := by
    rw [isClosed_closedBall.closure_eq]
    exact (closedBall_subset_closedBall (by linarith)).trans hU
  have hsmall (z) (hz : z ∈ T) : ‖P z‖ ≤ C * η :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      (hP.mono hsub).diffContOnCl (fun w hw' => hcircle w (frontier_closedBall_subset_sphere hw'))
        (subset_closure (closedBall_subset_closedBall (by linarith : R/8 ≤ R/2) hz))
  let i : Fin d := ⟨0,hd⟩
  have hlow (z) (hz : z ∈ T) : 1/2 ≤ ‖(H i - f) z‖ := by
    have h1 : ‖H i z‖ ≤ 1/2 := by
      have h2 := he z (hU (hT hz)) (0,i)
      change H i z = _ at h2
      rw [h2]
      refine (norm_le_pi_norm _ _).trans (((W z).le_opNorm _).trans ?_)
      refine (mul_le_mul ((hB z (hT hz)).trans (le_max_left _ 1)) (hsmall z hz)
        (norm_nonneg _) hD.le).trans ?_
      rw [← mul_assoc,mul_comm]
      exact (le_div_iff₀ (mul_pos hD hC)).mp (min_le_right _ _)
    have h2 := norm_le_norm_add_norm_sub (H i z) (1:ℂ)
    rw [norm_one] at h2
    simp only [Pi.sub_apply,f,b.one_of_mem_closedBall hz,Complex.ofReal_one]
    linarith
  have hc' := (((hH i).continuousOn.sub hf.continuous.continuousOn).mono (hT.trans hU)).norm
  have hl := (setIntegral_mono_on (integrableOn_const ht.measure_lt_top.ne)
    (hc'.integrableOn_compact ht) ht.measurableSet hlow).trans (hm _ hT ht i)
  rw [setIntegral_const,smul_eq_mul] at hl
  have hu' : η ≤ volume.real T / 4 := min_le_left _ _
  linarith

end Ensemble

