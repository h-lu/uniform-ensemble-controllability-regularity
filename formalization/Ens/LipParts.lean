module

public import Ens.Scale
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! An endpoint integration estimate by translation of a compact Lipschitz coefficient. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter
variable {f g : ℂ → ℂ} {U : Set ℂ} {a v : ℂ} {r : ℝ}

theorem shift_inside {u x : ℂ} (hu : ‖u‖ ≤ r/2)
    (hx : x ∈ closedBall a (r/2)) : x + u ∈ closedBall a r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_right_comm]
  rw [mem_closedBall,dist_eq_norm] at hx
  exact (norm_add_le _ _).trans (by linarith)

theorem shift_test_deriv (hr : 0 < r) (hU : closedBall a r ⊆ U) (ho : IsOpen U)
    (hf : Continuous f) (hs : tsupport f ⊆ closedBall a (r/2))
    (hg : ContDiffOn ℝ 1 g U) (hv : ‖v‖ = 1) :
    HasDerivAt (fun t : ℝ => ∫ x, f x * g (x + t • v))
      (∫ x, f x * fderiv ℝ g x v) 0 := by
  let T := closedBall a (r/2)
  let K := closedBall a r
  have ht : IsCompact T := isCompact_closedBall _ _
  have htU : T ⊆ U := (closedBall_subset_closedBall (by linarith : r/2 ≤ r)).trans hU
  have hfc : HasCompactSupport f := ht.of_isClosed_subset (isClosed_tsupport _) hs
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hfc
  obtain ⟨L,hL⟩ := (hg.mono hU).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  let S := closedBall (0:ℝ) (r/2)
  have hS : S ∈ nhds (0:ℝ) := closedBall_mem_nhds _ (by positivity)
  have hx (x) (hx : x ∈ T) (t : ℝ) (ht' : t ∈ S) : x + t • v ∈ K := by
    apply shift_inside _ hx
    rw [norm_smul,hv,mul_one]
    simpa only [dist_zero_right] using mem_closedBall.mp ht'
  let G (t : ℝ) (x : ℂ) := f x * g (x + t • v)
  have hint (t) (ht' : t ∈ S) : Integrable (G t) := by
    refine integrable_patch ht Subset.rfl (hf.continuousOn.mul ?_) fun x h => ?_
    · exact hg.continuousOn.comp (by fun_prop : ContinuousOn (fun x => x+t • v) T)
        (fun x hx' => hU (hx x hx' t ht'))
    · simp only [G,image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) h),zero_mul]
  have hi' : Integrable (fun x => f x * fderiv ℝ g x v) :=
    integrable_patch ht htU (hf.continuousOn.mul
      (((hg.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn).clm_apply continuousOn_const))
      fun x h => by rw [image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) h),zero_mul]
  have hl (x : ℂ) : LipschitzOnWith (Real.nnabs (‖f x‖ * L)) (fun t => G t x) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t h₁ t' h₂
    rw [Real.coe_nnabs,abs_of_nonneg (by positivity)]
    by_cases h : x ∈ T
    · simp only [G,dist_eq_norm,← mul_sub,norm_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (hL.norm_sub_le (hx x h _ h₁) (hx x h _ h₂)).trans ?_
      rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hv,mul_one]
    · simp only [G,image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) h),
        zero_mul,dist_self,norm_zero,le_refl]
  have hd (x : ℂ) : HasDerivAt (fun t => G t x) (f x * fderiv ℝ g x v) 0 := by
    by_cases h : x ∈ T
    · have hh : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 :=
        ((hg.contDiffAt (ho.mem_nhds (htU h))).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
      exact hh.const_mul (f x)
    · simp only [G,image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) h),zero_mul]
      exact hasDerivAt_const _ _
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (F := G) hS
    (eventually_of_mem hS fun t ht' => (hint t ht').aestronglyMeasurable)
    (hint 0 (mem_of_mem_nhds hS)) hi'.aestronglyMeasurable (ae_of_all _ hl)
    (hi.norm.mul_const _) (ae_of_all _ hd)).2


theorem shift_test_bound {L : ℝ≥0} (hs : tsupport f ⊆ closedBall a (r/2))
    (hf : Continuous f) (hl : LipschitzOnWith L f (closedBall a r))
    (hg : ContinuousOn g (closedBall a r)) {u : ℂ} (hu : ‖u‖ ≤ r/2) :
    ‖(∫ x, f x * g (x + u)) - (∫ x, f x * g x)‖ ≤ L * ‖u‖ * areaNorm (closedBall a r) g := by
  let K := closedBall a r
  have hk : IsCompact K := isCompact_closedBall _ _
  have hu' : ‖-u‖ ≤ r/2 := by simpa
  have h1 (x) (hx : x ∉ K) : f (x-u) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx
      (by simpa only [sub_add_cancel] using shift_inside hu (hs h))
  have h2 (x) (hx : x ∉ K) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx
      (closedBall_subset_closedBall (by linarith [norm_nonneg u] : r/2 ≤ r) (hs h))
  have hl' (x) (hx : x ∈ K) : ‖f (x-u) - f x‖ ≤ L * ‖u‖ := by
    by_cases h : x - u ∈ K
    · simpa only [sub_right_comm x u x,sub_self,zero_sub,norm_neg] using hl.norm_sub_le h hx
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport fun h' => h
        (by rw [sub_eq_add_neg]; exact shift_inside hu' (hs h'))
      rw [hz,h2 (x-u) h,sub_zero,norm_zero]
      positivity
  have he : (∫ x, f x * g (x+u)) = ∫ x in K, f (x-u) * g x := by
    rw [← integral_sub_right_eq_self (fun x => f x * g (x + u)) u,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [h1 x hx,zero_mul])]
    simp only [sub_add_cancel]
  rw [he,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (f := fun x => f x * g x) (fun x hx => by rw [h2 x hx,zero_mul])]
  have ht : Continuous (fun x => f (x-u)) := by fun_prop
  rw [← integral_sub (f := fun x => f (x-u) * g x) (g := fun x => f x * g x) ((ht.continuousOn.mul hg).integrableOn_compact hk)
    ((hf.continuousOn.mul hg).integrableOn_compact hk),areaNorm,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.integrableOn_compact hk).norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hl' x hx) (norm_nonneg _)

theorem endpoint_line_bound (hr : 0 < r) (hU : closedBall a r ⊆ U) (ho : IsOpen U)
    (hf : Continuous f) (hs : tsupport f ⊆ closedBall a (r/2))
    {L : ℝ≥0} (hl : LipschitzOnWith L f (closedBall a r))
    (hg : ContDiffOn ℝ 1 g U) (hv : ‖v‖ = 1) :
    ‖∫ x, f x * fderiv ℝ g x v‖ ≤ L * areaNorm (closedBall a r) g := by
  apply (shift_test_deriv hr hU ho hf hs hg hv).le_of_lip'
    (mul_nonneg (NNReal.coe_nonneg _) (areaNorm_nonneg _ _))
  filter_upwards [closedBall_mem_nhds (0:ℝ) (half_pos hr)] with t ht
  have h : ‖t • v‖ ≤ r/2 := by
    rw [norm_smul,hv,mul_one]
    simpa only [dist_zero_right] using mem_closedBall.mp ht
  simpa only [zero_smul,add_zero,norm_smul,hv,mul_one,sub_zero,mul_right_comm (L:ℝ) ‖t‖]
    using shift_test_bound hs hf hl (hg.continuousOn.mono hU) h


theorem endpoint_db_bound (hr : 0 < r) (hU : closedBall a r ⊆ U) (ho : IsOpen U)
    (hf : Continuous f) (hs : tsupport f ⊆ closedBall a (r/2))
    {L : ℝ≥0} (hl : LipschitzOnWith L f (closedBall a r)) (hg : ContDiffOn ℝ 1 g U) :
    ‖∫ x, f x * db g x‖ ≤ L * areaNorm (closedBall a r) g := by
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall a _).of_isClosed_subset (isClosed_tsupport _) hs
  have hi (v : ℂ) : Integrable (fun x => f x * fderiv ℝ g x v) :=
    integrable_patch hfc (hs.trans ((closedBall_subset_closedBall (by linarith)).trans hU))
      (hf.continuousOn.mul
        ((hg.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const))
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have he (x) : f x * db g x = (2:ℂ)⁻¹ *
      (f x * fderiv ℝ g x 1 + Complex.I * (f x * fderiv ℝ g x Complex.I)) := by
    rw [db_apply]; ring
  simp_rw [he]
  rw [integral_const_mul,integral_add (hi 1) ((hi _).const_mul Complex.I),integral_const_mul,
    norm_mul,norm_inv,Complex.norm_ofNat]
  have h {v : ℂ} := endpoint_line_bound (v := v) hr hU ho hf hs hl hg
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith [h (v := 1) norm_one,h Complex.norm_I]

end Ensemble

