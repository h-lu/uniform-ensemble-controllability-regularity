module

public import Ens.BandRunge
public import Ens.Vertical

/-! Uniformly small Cauchy corrections on the working disk. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

variable {ψ : ℂ → ℂ}

theorem zero_mul_lim (C : ℝ) : Tendsto (fun x : ℝ => x * C) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
  simpa only [zero_mul] using h.mul_const C

theorem small_source (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (h : Small (tsupport ψ) (fun n => ev (p n))) :
    Tendsto (fun n => (eLpNorm (ψ * ev (p n)) 3 volume).toReal) atTop (𝓝 0) := by
  have h3 : MemLp ψ 3 volume := hc.memLp_of_hasCompactSupport hk
  have hlim := zero_mul_lim (eLpNorm ψ 3 volume).toReal
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := ((hlim.eventually (gt_mem_nhds he)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and (self_mem_nhdsWithin (s := Ioi 0) (a := 0))).exists
  have hδ' : 0 < δ := hδ
  filter_upwards [h.uniform hk (Subset.refl _) hδ'] with n hn
  have hb : eLpNorm (ψ * ev (p n)) 3 volume ≤ eLpNorm (δ • ψ) 3 volume := by
    refine eLpNorm_mono_ae (hc.mul (ev_entire _).continuous).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hδ'.le,Pi.mul_apply,norm_mul,mul_comm]
    by_cases hz : z ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right (hn z hz).le (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [dist_zero_right,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (h3.const_smul δ).eLpNorm_lt_top.ne hb).trans_lt ?_
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg hδ'.le]
  exact hd

theorem small_correction (hc : Continuous ψ) (hs : tsupport ψ ⊆ closedBall 0 r)
    (h : Small (tsupport ψ) (fun n => ev (p n))) :
    Small (ball 0 r) (fun n => kernelInv 0 (ψ * ev (p n))) := by
  have hk : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨C,hC,hb⟩ := cTransform_bound 0 0 r
  let k : ℂ := ((Real.pi : ℂ) * (↑(Nat.factorial 0) : ℂ))⁻¹
  have hlim := ((small_source hc hk h).const_mul C).const_mul ‖k‖
  rw [mul_zero,mul_zero] at hlim
  refine small_of_uniform (interior_maximal ball_subset_closedBall isOpen_ball) fun ε he => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
  intro z hz
  have hs' : tsupport (ψ * ev (p n)) ⊆ closedBall 0 r := tsupport_mul_subset_left.trans hs
  have hm : MemLp (ψ * ev (p n)) 3 volume :=
    (hc.mul (ev_entire _).continuous).memLp_of_hasCompactSupport
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs')
  rw [kernelInv,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb _ hm hs' z hz) (norm_nonneg k)).trans_lt hn

theorem disk_approx {f : ℂ → ℂ} (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hd : DifferentiableOn ℂ f (ball 0 (r+1))) (he : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z ∈ closedBall (0:ℂ) r, ‖ev P z - f z‖ < ε := by
  obtain ⟨P,hP⟩ := taylor_record (isCompact_closedBall 0 r)
    (show 0 < r+1/2 by linarith) (closedBall_subset_ball (by linarith))
    (hd.mono (closedBall_subset_ball (by linarith))) (smooth_nat hf 0)
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hP.start ε he).exists
  exact ⟨P n,fun z hz => by rw [← dist_eq_norm,dist_comm]; exact hn _ hz⟩


theorem smooth_correct {f : ℕ → ℂ → ℂ} (hr : 0 < r) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ closedBall 0 (r+2))
    (h : Small (tsupport ψ) (fun n => ev (p n)))
    (heq : ∀ n, EqOn (db (f n)) (ψ * ev (p n)) (ball 0 (r+1))) :
    ∃ q : ℕ → Polynomial ℂ, Small (ball 0 r) (fun n z => ev (q n) z - f n z) := by
  let g n := ψ * ev (p n)
  let a n := f n - kernelInv 0 (g n)
  have hg (n) : ContDiff ℝ ∞ (g n) := hψ.mul (ev_smooth _)
  have hk (n) : HasCompactSupport (g n) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left.trans hs)
  have hc (n) := kernelInv_smooth 0 (hg n) (hk n)
  have ha (n) : ContDiff ℝ ∞ (a n) := (hf n).sub (hc n)
  have hd (n) : DifferentiableOn ℂ (a n) (ball 0 (r+1)) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rw [← db_CR ((ha n).differentiable (by simp) _)]
    have e : db (kernelInv 0 (g n)) = g n := dbJ_kernelInv 0 (hg n) (hk n)
    change db (fun x => f n x - kernelInv 0 (g n) x) z = 0
    rw [db_sub ((hf n).differentiable (by simp) _) ((hc n).differentiable (by simp) _),
      e,heq n hz,show ψ * ev (p n) = g n from rfl,sub_self]
  choose q hq using fun n => disk_approx hr (ha n) (hd n)
    (show 0 < 1/((n:ℝ)+1) by positivity)
  have hqa : Small (ball 0 r) (fun n z => ev (q n) z - a n z) := by
    refine small_of_uniform (interior_maximal ball_subset_closedBall isOpen_ball) fun ε he => ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds he)] with n hn
    exact fun z hz => (hq n z hz).trans hn
  have hh := (small_correction hψ.continuous hs h).mono
    (ball_subset_ball (show r ≤ r+2 by linarith))
  refine ⟨q,?_⟩
  simpa only [a,g,Pi.sub_apply,show ∀ x y z : ℂ, x-(y-z)-z = x-y by intros; abel]
    using hqa.sub hh

end Trunc
end Ensemble

