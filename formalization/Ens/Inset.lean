module

public import Ens.Mollify

/-! A shrinking family of averaging kernels, including a uniform margin at the boundary. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
  {Q : Set ℂ} {j k q d m : ℕ} {p : ℝ≥0∞} {φ : ℂ → ℝ} {z x c : ℂ} {r t : ℝ}

structure Inset (Q : Set ℂ) where
  rect : Rectangle Q
  c : ℂ
  r : ℝ
  pos : 0 < r
  inside : closedBall c r ⊆ interior Q

theorem Rectangle.inset (hQ : Rectangle Q) : Nonempty (Inset Q) := by
  obtain ⟨x,hx⟩ := hQ.open_nonempty
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  exact ⟨⟨hQ,x,r,hr,hs⟩⟩

namespace Inset

def gap (n : ℕ) : ℝ := 1 / ((n:ℝ)+1) / 2
def ratio (n : ℕ) := 1 - gap n

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

theorem ratio_bounds (n : ℕ) : ratio n ∈ Icc (1/2:ℝ) 1 := by
  have h : 1 / ((n:ℝ)+1) ≤ 1 := div_le_self (by norm_num) (by simp)
  unfold ratio gap
  constructor
  · linarith
  · exact sub_le_self _ (gap_pos n).le

theorem ratio_pos (n : ℕ) : 0 < ratio n := lt_of_lt_of_le (by norm_num) (ratio_bounds n).1

theorem gap_limit : Tendsto gap atTop (𝓝 0) := by
  simpa only [zero_div] using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2:ℝ)

theorem ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  simpa only [sub_zero] using! gap_limit.const_sub (1:ℝ)

variable (D : Inset Q) (n : ℕ)

def center (x : ℂ) := gap n • D.c + ratio n • x

def bump : ContDiffBump (0:ℂ) :=
  ⟨gap n * D.r / 2, gap n * D.r, half_pos (mul_pos (gap_pos n) D.pos),
    half_lt_self (mul_pos (gap_pos n) D.pos)⟩

def kernel := (D.bump n).normed volume
def weight (x y : ℂ) := D.kernel n (D.center n x - y)

def sample (f : ℂ → E) (x : ℂ) := avgK Q (D.kernel n) f (D.center n x)
def scaled (j : ℕ) (f : ℂ → E) (x : ℂ) := ratio n ^ j • D.sample n f x

theorem center_cont : Continuous (D.center n) := by unfold center; fun_prop

theorem center_inside (hx : x ∈ Q) (y : ℂ)
    (hy : D.center n x-y ∈ tsupport (D.kernel n)) : y ∈ interior Q := by
  rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right] at hy
  change ‖D.center n x-y‖ ≤ gap n * D.r at hy
  let z := D.c - (gap n)⁻¹ • (D.center n x-y)
  have hz : z ∈ interior Q := by
    apply D.inside
    rw [mem_closedBall,dist_eq_norm,show z-D.c = -((gap n)⁻¹ • (D.center n x-y)) by
      unfold z; abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (gap_pos n))]
    exact (inv_mul_le_iff₀ (gap_pos n)).2 hy
  apply D.rect.convex.combo_interior_self_subset_interior (gap_pos n) (ratio_pos n).le
    (show gap n + ratio n = 1 by unfold ratio; ring)
  exact ⟨gap n • z,⟨z,hz,rfl⟩,ratio n • x,⟨x,hx,rfl⟩,by
    rw [show z = _ - _ from rfl,smul_sub,smul_inv_smul₀ (gap_pos n).ne',center]; abel_nf⟩

theorem weight_cont (x : ℂ) : Continuous (D.weight n x) :=
  (D.bump n).continuous_normed.comp (continuous_const.sub continuous_id)

theorem weight_nonneg (x y : ℂ) : 0 ≤ D.weight n x y := (D.bump n).nonneg_normed _

theorem weight_mass (hx : x ∈ Q) : (∫ y in interior Q, D.weight n x y) = 1 := by
  unfold weight
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    image_eq_zero_of_notMem_tsupport (f := D.kernel n) (mt (D.center_inside n hx y) hy))]
  exact (integral_sub_left_eq_self (D.kernel n) volume (D.center n x)).trans
    (D.bump n).integral_normed

theorem sample_smooth (hf : IntegrableOn f (interior Q)) :
    ContDiff ℝ ∞ (D.sample n f) :=
  (avgK_smooth hf (D.bump n).contDiff_normed (D.bump n).hasCompactSupport_normed).comp
    (f := D.center n) (by unfold center; fun_prop)

theorem sample_partial {f : ℂ → Vec ℂ d} {J : Jets d q} (hp : 1 ≤ p)
    (hf : SobolevData Q q p f J) (j : Fin (q+1)) (v : Directions j) (hx : x ∈ Q) :
    realPartial v (D.sample n f) x = D.scaled n j (J j v) x := by
  let _ : IsFiniteMeasure (volume.restrict (interior Q)) := isFiniteMeasure_restrict.mpr D.rect.finite.ne
  have hi : IntegrableOn f (interior Q) := hf.1.integrable hp
  have ha : ContDiff ℝ ∞ (avgK Q (D.kernel n) f) :=
    avgK_smooth hi (D.bump n).contDiff_normed (D.bump n).hasCompactSupport_normed
  unfold sample center
  rw [partial_comp_affine ha]
  exact congrArg (ratio n ^ j.val • ·)
    (avgK_weak D.rect hp hf (D.bump n).contDiff_normed (D.bump n).hasCompactSupport_normed
      (D.center_inside n hx) j v)


theorem weight_lp (x : ℂ) (p : ℝ≥0∞) :
    MemLp (D.weight n x) p (volume.restrict (interior Q)) :=
  compact_memLp D.rect.compact (D.weight_cont n x).continuousOn p

theorem weight_smul (hf : IntegrableOn f (interior Q)) (x : ℂ) :
    IntegrableOn (fun y => D.weight n x y • f y) (interior Q) :=
  Integrable.smul_of_top_right hf (D.weight_lp n x ⊤)

theorem weight_integrable (x : ℂ) : IntegrableOn (D.weight n x) (interior Q) :=
  memLp_one_iff_integrable.mp (D.weight_lp n x 1)

theorem weight_radius (x : ℂ) (y : ℂ) (hy : D.weight n x y ≠ 0) :
    dist x y ≤ gap n * (dist x D.c + D.r) := by
  have h : D.center n x-y ∈ tsupport (D.kernel n) :=
    subset_tsupport (D.kernel n) hy
  rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right] at h
  rw [mul_add]
  refine (dist_triangle _ (D.center n x) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,show x-D.center n x = gap n • (x-D.c) by
      unfold center ratio; rw [sub_smul,one_smul,smul_sub]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (gap_pos n),dist_eq_norm]
  · rw [dist_eq_norm]; exact h

variable [CompleteSpace E]

theorem sample_close (hf : IntegrableOn f (interior Q)) (hx : x ∈ Q) (ε : ℝ)
    (he : ∀ y ∈ Q, dist x y ≤ gap n * (dist x D.c + D.r) → dist (f x) (f y) ≤ ε) :
    dist (f x) (D.sample n f x) ≤ ε := by
  have h₁ : Integrable (D.weight n x) (volume.restrict (interior Q)) := D.weight_integrable n x
  rw [dist_eq_norm]
  have hh : f x - D.sample n f x =
      ∫ y in interior Q, (D.weight n x y • f x - D.weight n x y • f y) := by
    rw [integral_sub (h₁.smul_const _) (D.weight_smul n hf x),integral_smul_const,
      D.weight_mass n hx,one_smul]
    rfl
  rw [hh]
  refine (norm_integral_le_of_norm_le (h₁.mul_const ε) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
    by_cases h : D.weight n x y = 0
    · simp [h]
    · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (D.weight_nonneg n x y),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (he _ (interior_subset hy) (D.weight_radius n x _ h))
        (D.weight_nonneg _ _ _)
  · rw [integral_mul_const,D.weight_mass n hx,one_mul]

theorem sample_limit (hf : ContinuousOn f Q) : TendstoUniformlyOn (fun n => D.sample n f) f atTop Q := by
  have hi := memLp_one_iff_integrable.mp (compact_memLp D.rect.compact hf 1)
  obtain ⟨C,hC⟩ := D.rect.compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => y-D.c) Q from (continuous_id.sub continuous_const).continuousOn)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (D.rect.compact.uniformContinuousOn_of_continuous hf) _ (half_pos hε)
  have h := gap_limit.mul_const (C + D.r)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  refine (D.sample_close n hi hx _ ?_).trans_lt (half_lt_self hε)
  intro y hy hxy
  apply le_of_lt (hu x hx y hy ?_)
  rw [dist_eq_norm x D.c] at hxy
  exact hxy.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add_left (hC x hx) _)
    (gap_pos n).le).trans_lt hn)

theorem scaled_limit (hf : ContinuousOn f Q) (j : ℕ) :
    TendstoUniformlyOn (fun n => D.scaled n j f) f atTop Q := by
  obtain ⟨C,hC⟩ := D.rect.compact.exists_bound_of_continuousOn hf
  have h := (((ratio_limit.pow j).sub_const 1).norm).mul_const C
  simp only [one_pow,sub_self,norm_zero,zero_mul] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (D.sample_limit hf) _ (half_pos hε),
    h.eventually (gt_mem_nhds (half_pos hε))] with n hn hk
  intro x hx
  rw [dist_comm,dist_eq_norm,scaled,show ratio n^j • D.sample n f x - f x =
    ratio n^j • (D.sample n f x - f x) + (ratio n^j - 1) • f x by
      rw [smul_sub,sub_smul,one_smul]; abel]
  refine (norm_add_le _ _).trans_lt (add_halves ε ▸ ?_)
  apply add_lt_add
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (ratio_pos n) _),← dist_eq_norm,dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (ratio_pos n).le
      (ratio_bounds n).2)).trans_lt (hn x hx)
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)).trans_lt hk

end Inset
end Ensemble

