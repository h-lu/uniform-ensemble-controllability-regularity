module

public import Ens.KernelLp

/-! Differentiation of the weakly singular area integrals, including the normalization at order one. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff Real
variable {R : ℝ} {x y z : ℂ} {n b : ℕ}

variable {g : ℂ → ℂ}

theorem cTransform_dir (n b : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x v : ℂ) :
    fderiv ℝ (cTransform (n+1) b g) x v =
      ((n+b+1:ℕ):ℂ) * conj v * cTransform n b g x -
      ((b+1:ℕ):ℂ) * v * cTransform n (b+1) g x := by
  let A := ((n+b+1:ℕ):ℂ) * conj v
  let B := ((b+1:ℕ):ℂ) * v
  let D := fun t : ℝ => fun w : ℂ =>
    t⁻¹ • (ck (n+1) b (x+t • v-w) * g w - ck (n+1) b (x-w) * g w)
  let E := fun w : ℂ => A * (ck n b (x-w) * g w) - B * (ck n (b+1) (x-w) * g w)
  have hi := fun n b => cTransform_integrable n b hg.continuous hc
  have hx : ∀ᵐ w : ℂ, x-w ≠ 0 := ae_iff.mpr (by simp [sub_eq_zero])
  obtain ⟨M,hM⟩ := hc.isCompact.isBounded.subset_closedBall (0:ℂ)
  let R := ‖x‖+|M|+‖v‖+1
  obtain ⟨C,hC,ho⟩ := ck_osc n b (show 0 < R by unfold R; positivity)
  let bound := fun w => (C*‖v‖) * ‖ck 0 0 (x-w) * g w‖
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ w : ℂ, ‖D t w‖ ≤ bound w := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)]
      with t ht ht'
    have ht0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    rw [mem_ball,dist_zero_right] at ht'
    filter_upwards [hx] with w hw
    by_cases h : w ∈ tsupport g
    · have hwM := hM h
      rw [mem_closedBall,dist_zero_right] at hwM
      have h1 : ‖x-w‖ ≤ R := by
        unfold R
        linarith [norm_sub_le x w,le_abs_self M,norm_nonneg v]
      have h2 : ‖x+t • v-w‖ ≤ R := by
        unfold R
        have hh := norm_add_le x (t • v)
        rw [norm_smul] at hh
        nlinarith [norm_sub_le (x+t • v) w,le_abs_self M,norm_nonneg v]
      have h3 := ho hw h1 h2
      rw [show x+t • v-w-(x-w)=t • v by abel,norm_smul] at h3
      unfold D bound
      rw [← sub_mul,norm_smul,norm_inv,norm_mul,ck_zero,norm_mul,norm_inv]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3
        (norm_nonneg _)) (by positivity)).trans_eq ?_
      field_simp
    · simp [D,bound,image_eq_zero_of_notMem_tsupport h]
  have hl : ∀ᵐ w : ℂ, Tendsto (fun t => D t w) (𝓝[≠] (0:ℝ)) (𝓝 (E w)) := by
    filter_upwards [hx] with w hw
    have hh := ((ck_dir n b hw v).mul_const (g w)).tendsto_slope_zero
    simpa only [D,E,A,B,zero_add,zero_smul,add_zero,sub_add_eq_add_sub,sub_mul,mul_assoc]
      using hh
  have hD := tendsto_integral_filter_of_dominated_convergence (F := D) bound
    (Eventually.of_forall fun t =>
      (((hi (n+1) b (x+t • v)).sub (hi (n+1) b x)).smul t⁻¹).aestronglyMeasurable)
    hb ((hi 0 0 x).norm.const_mul _) hl
  have hs := hasLineDerivAt_iff_tendsto_slope_zero.mp
    ((((cTransform_smooth (n+1) b hg hc).differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v)
  have he : ∫ w, E w = A * cTransform n b g x - B * cTransform n (b+1) g x := by
    unfold E
    rw [integral_sub ((hi n b x).const_mul _) ((hi n (b+1) x).const_mul _),
      integral_const_mul,integral_const_mul,cTransform_swap,cTransform_swap]
  rw [he] at hD
  refine tendsto_nhds_unique hs (hD.congr' (Eventually.of_forall fun t => ?_))
  dsimp only [D]
  rw [integral_smul,integral_sub (hi _ _ _) (hi _ _ _),cTransform_swap,cTransform_swap]


theorem db_ct_succ (n : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    db (cTransform (n+1) 0 g) = fun z => ((n+1:ℕ):ℂ) * cTransform n 0 g z := by
  funext z
  rw [db_apply,cTransform_dir _ _ hg hc,cTransform_dir _ _ hg hc]
  simp only [map_one,conj_I,Nat.add_zero]
  linear_combination (-(cTransform n 1 g z + ((n+1:ℕ):ℂ)*cTransform n 0 g z)/2) * I_sq

open SeveralComplexVariables

theorem db_ct_zero (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    db (cTransform 0 0 g) = fun z => (π : ℂ) * g z := by
  funext z
  -- Specialize the first-variable transform to the zero parameter space.
  let G := Fin 0 → ℂ
  let L := ContinuousLinearMap.inl ℝ ℂ G
  let f := g ∘ (Prod.fst : ℂ × G → ℂ)
  have hf : ContDiff ℝ 1 f := (hg.of_le (by simp)).comp contDiff_fst
  have hs : HasCompactSupport f := hc.comp_homeomorph (Homeomorph.prodUnique ℂ G)
  have ht : (fun w => (π:ℂ)⁻¹ * cTransform 0 0 g w) = cauchyTransformFst f ∘ L := by
    funext w
    simp only [cTransform_apply,ck_zero]
    rfl
  have hc' := (hasFDerivAt_cauchyTransformFst hf hs (L z)).differentiableAt
  apply mul_left_cancel₀ (inv_ne_zero (show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero))
  rw [← db_const_mul _ ((cTransform_smooth 0 0 hg hc).differentiable (by simp) z),ht,
      db,fderiv_comp z hc' (L.differentiableAt),L.hasFDerivAt.fderiv]
  have he := dbarAlong_fderiv_cauchyTransformFst hf hs (L z) ((1:ℂ),(0:G))
  rw [integral_inv_smul_dbarAlong_fderiv_sub hf hs] at he
  simpa only [dbarAlong,ContinuousLinearMap.comp_apply,L,ContinuousLinearMap.inl_apply,
    Prod.smul_mk,smul_zero,smul_eq_mul,f,Function.comp_apply] using he

def kernelInv (n : ℕ) (g : ℂ → ℂ) (z : ℂ) :=
  ((π:ℂ) * (n.factorial:ℂ))⁻¹ * cTransform n 0 g z

theorem kernelInv_smooth (n : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (kernelInv n g) :=
  contDiff_const.mul (cTransform_smooth n 0 hg hc)

theorem dbJ_ct (n : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    dbJ (n+1) (cTransform n 0 g) = fun z => (π:ℂ) * (n.factorial:ℂ) * g z := by
  induction n with
  | zero => simpa only [dbJ_succ',dbJ_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
      db_ct_zero hg hc
  | succ n ih =>
    rw [dbJ_succ',db_ct_succ _ hg hc]
    funext z
    have h := (cTransform_smooth n 0 hg hc).of_le
      (show (↑(n+1:ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by exact WithTop.coe_le_coe.mpr le_top)
    rw [dbJ_const_mul isOpen_univ _ h.contDiffOn le_rfl (mem_univ z),ih,Nat.factorial_succ,
      Nat.cast_mul]
    ring

theorem dbJ_kernelInv (n : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    dbJ (n+1) (kernelInv n g) = g := by
  funext z
  have h := (cTransform_smooth n 0 hg hc).of_le
    (show (↑(n+1:ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by exact WithTop.coe_le_coe.mpr le_top)
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold kernelInv
  rw [dbJ_const_mul isOpen_univ _ h.contDiffOn le_rfl (mem_univ z),dbJ_ct n hg hc]
  exact inv_mul_cancel_left₀ (mul_ne_zero hp hn) _

end Ensemble

