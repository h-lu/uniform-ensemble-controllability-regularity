module

public import Ens.Primitive

/-! Simultaneous approximation of vertical primitives in the two norms used in (9.7). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

theorem dir_vertical (ha : Differentiable ℝ a) (b : Bool) :
    dir b (vertical a) = (axis b).im • vertical (deriv a) := by
  funext z
  have hd := (ha z.im).hasDerivAt.ofReal_comp.hasFDerivAt.comp z imCLM.hasFDerivAt
  unfold dir vertical
  rw [show (fun z => (a z.im:ℂ)) = (fun x => (a x:ℂ)) ∘ im from rfl,hd.fderiv]
  rfl

theorem RealLim.vertical {F : ℕ → ℝ → ℝ} (ht : RealLim F a) (hc : IsCompact Q) :
    TendstoUniformlyOn (fun n => Ensemble.vertical (F n)) (Ensemble.vertical a) atTop Q :=
  ofRealCLM.uniformContinuous.comp_tendstoUniformlyOn
    (((ht _ (hc.image continuous_im)).comp im).mono (subset_preimage_image _ _))

theorem rec_ip {F : ℕ → ℝ → ℝ} (ht : RealLim F a) (hF : ∀ n, Continuous (F n))
    (ha : Continuous a) (hc : IsCompact Q) (n : ℕ) :
    RealLim (fun i => ip n (F i)) (ip n a) ∧
      RecConv Q n (fun i => vertical (ip n (F i))) (vertical (ip n a)) := by
  induction n with
  | zero =>
    exact ⟨ht,recConv_zero (fun i => ofRealCLM.continuous.comp ((hF i).comp continuous_im))
      (ofRealCLM.continuous.comp (ha.comp continuous_im)) (ht.vertical hc)⟩
  | succ n ih =>
    have h1 := ih.1.prim (fun i => ip_cont (hF i) _) (ip_cont ha _)
    simp only [ip_succ]
    have h2 (a : ℝ → ℝ) (ha : Continuous a) :
        ContDiff ℝ ((n+1):ℕ) (vertical (prim (ip n a))) := by
      rw [← ip_succ]
      exact vertical_smooth (by simpa using ip_smooth (show ContDiff ℝ (0:ℕ) a by simpa) (n+1))
    refine ⟨h1,recConv_succ (fun i => h2 _ (hF i)) (h2 _ ha) (h1.vertical hc) fun b => ?_⟩
    have he (a : ℝ → ℝ) (ha : Continuous a) :
        dir b (vertical (prim (ip n a))) =
          (fun _ => ((axis b).im:ℂ)) * vertical (ip n a) := by
      rw [dir_vertical (fun z => (prim_hasDeriv (ip_cont ha _) z).differentiableAt),
        prim_deriv (ip_cont ha _)]
      funext z
      simp
    simp only [he _ (hF _),he _ ha]
    let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hc
    exact (recConv_const Q contDiff_const).mul ih.2

def Lifted (h : ℕ) (u : Three T) (a : ℝ → ℝ) : Prop :=
  ∃ F : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (F i)) ∧
    (∀ Q : Set ℂ, IsCompact Q → ∀ q < h, RecConv Q q
      (fun i => vertical (F i)) (vertical a)) ∧
    Tendsto (fun i => cube T (vertical (iteratedDeriv h (F i)))) atTop (𝓝 u)

theorem lifted_lip {B : ℝ≥0} {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hb : ∀ n y, ‖F n y‖ ≤ B)
    (ht : Tendsto (fun n => cube T (vertical (F n))) atTop (𝓝 u)) (k : ℕ) :
    ∃ b : ℝ → ℝ, LipschitzWith B b ∧ Lifted (k+1) u (ip k b) := by
  obtain ⟨b,hb,φ,hφ,h⟩ := primitive_subseq (fun n => (hF n).continuous) hb
  refine ⟨b,hb,fun n => ip (k+1) (F (φ n)),fun n => ip_inf (hF _) _,?_,?_⟩
  · intro Q hQ q hq
    exact (rec_ip h (fun n => prim_cont (hF _).continuous) hb.continuous hQ k).2.mono
      (Nat.le_of_lt_succ hq)
  · have he (n) : iteratedDeriv (k+1) (ip (k+1) (F n)) = F n := by
      simpa using ip_deriv (hF n).continuous (k+1) 0
    simp only [he]
    exact ht.comp hφ.tendsto_atTop


theorem smooth_approx_vert {a : ℕ → ℝ → ℝ} (ha : ∀ i, Continuous (a i)) :
    ∃ F : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (F i)) ∧ ∀ i y, dist (F i y) (a i y) < 1/((i:ℝ)+1) := by
  choose F hF h _ using fun i => (ha i).exists_contDiff_approx ⊤
    (ε := fun _ => 1/((i:ℝ)+1)) continuous_const (fun _ => by positivity)
  exact ⟨F,hF,h⟩

theorem cube_smooth_approx {F a : ℕ → ℝ → ℝ} (hc : IsCompact T)
    (ha : ∀ i, Continuous (a i)) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (h : ∀ i y, dist (F i y) (a i y) < 1/((i:ℝ)+1)) :
    Tendsto (fun i => cube T (vertical (F i)) - cube T (vertical (a i))) atTop (𝓝 0) := by
  have h1 := fun i => inThree_cont hc (vertical_smooth (hF i)).continuous
  have h2 := fun i => inThree_cont (g := vertical (a i)) hc
    (ofRealCLM.continuous.comp ((ha i).comp continuous_im))
  have h0 : InThree T 0 := MemLp.zero
  have he : cube T 0 = 0 := by rw [cube_eq h0]; rfl
  have hd (i : ℕ) (z : ℂ) :
      ‖(vertical (F i) - vertical (a i)) z‖ < 1/((i:ℝ)+1) := by
    simpa only [Pi.sub_apply,vertical,← ofReal_sub,norm_real,dist_eq_norm] using h i z.im
  simp_rw [← cube_sub (h1 _) (h2 _)]
  rw [← he]
  refine cube_bounded_limit hc (fun i => (h1 i).sub (h2 i)) h0 (C := 1)
    (fun i => ae_of_all _ fun z => (hd i z).le.trans (div_le_self (by norm_num) (by simp)))
    (ae_of_all _ fun z => ?_)
  exact squeeze_zero_norm (fun i => (hd i z).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem lift_continuous (hc : IsCompact T) (ha : Continuous a) (k : ℕ) :
    Lifted k (cube T (vertical a)) (ip k a) := by
  obtain ⟨F,hF,h⟩ := smooth_approx_vert (a := fun _ => a) (fun _ => ha)
  have ht : RealLim F a := by
    intro K _
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with i hi
    intro x _
    rw [dist_comm]
    exact (h i x).trans hi
  refine ⟨fun i => ip k (F i),fun i => ip_inf (hF _) _,fun Q hQ q hq =>
    (rec_ip ht (fun i => (hF i).continuous) ha hQ k).2.mono hq.le,?_⟩
  have he (i) : iteratedDeriv k (ip k (F i)) = F i := by
    simpa using ip_deriv (hF i).continuous k 0
  simp only [he]
  simpa only [sub_add_cancel,zero_add] using
    (cube_smooth_approx (a := fun _ => a) hc (fun _ => ha) hF h).add
      (tendsto_const_nhds (x := cube T (vertical a)))

theorem lift_weight {B : ℝ≥0} {hc : IsCompact T} (hw : VerticalWeight hc u)
    (ha : Continuous a) (hb : ∀ y, ‖a y‖ ≤ B) (k : ℕ) :
    ∃ b, LipschitzWith (B+1) b ∧
      Lifted (k+1) (multThree hc (show Continuous (vertical a) from
        ofRealCLM.continuous.comp (ha.comp continuous_im)) u) (ip k b) := by
  obtain ⟨v,hv,h⟩ := hw.approx
  let g := fun i => v i * a
  have hg (i) : Continuous (g i) := (hv i).smooth.continuous.mul ha
  obtain ⟨F,hF,h'⟩ := smooth_approx_vert hg
  have hA : Continuous (vertical a) := ofRealCLM.continuous.comp (ha.comp continuous_im)
  have ht : Tendsto (fun i => cube T (vertical (g i))) atTop (𝓝 (multThree hc hA u)) := by
    have h1 := (multThree hc hA).continuous.continuousAt.tendsto.comp h
    have he (i) : vertical (g i) = vertical (v i) * vertical a := by
      ext z : 1
      simp [vertical,g]
    simpa only [Function.comp_def,multThree_cube hc hA (inThree_cont hc (hv _).cont),he] using h1
  have hh := (cube_smooth_approx hc hg hF h').add ht
  simp only [sub_add_cancel,zero_add] at hh
  refine lifted_lip hF ?_ hh k
  intro i y
  have h1 : ‖g i y‖ ≤ B := by
    rw [show g i y = v i y * a y from rfl,norm_mul,Real.norm_eq_abs,abs_of_pos ((hv i).pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hv i).le _)).trans (hb y)
  have h2 := h' i y
  rw [dist_eq_norm] at h2
  push_cast
  linarith [norm_le_norm_sub_add (F i y) (g i y),
    div_le_self (a := (1:ℝ)) (b := (i:ℝ)+1) (by norm_num) (by simp)]


theorem Lifted.apply [CompactSpace Q] {h : ℕ} {L : RecDual Q q} {W : ThreeDual T}
    (hu : Lifted h u a) (hc : IsCompact T) (hW : Represents h L W) (hq : q < h)
    (P : Polynomial ℂ) :
    L (record Q q (vertical a * ev P)) = kappa^h * W (actThree hc u P) := by
  obtain ⟨F,hF,hrec,ht⟩ := hu
  have ht' := ((hrec Q (isCompact_iff_compactSpace.mpr inferInstance) q hq).mul
    (recConv_const Q (smooth_nat (ev_smooth P) q))).tendsto
  have h1 := L.continuous.continuousAt.tendsto.comp ht'
  have h2 := (W.continuous.continuousAt.tendsto.comp
    ((multThree hc (ev_entire P).continuous).continuous.continuousAt.tendsto.comp ht)).const_mul
      (kappa^h)
  refine tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun i => ?_))
  have hv := vertical_smooth (hF i)
  have hx : ContDiff ℝ ∞ (vertical (F i) * ev P) := hv.mul (ev_smooth P)
  have hi : InThree T (vertical (iteratedDeriv h (F i))) :=
    inThree_cont hc (ofRealCLM.continuous.comp
      (((smooth_nat (hF i) h).continuous_iteratedDeriv h le_rfl).comp continuous_im))
  have he : dbJ h (vertical (F i) * ev P) =
      kappa^h • (vertical (iteratedDeriv h (F i)) * ev P) := by
    rw [dbJ_times_ev (smooth_nat hv h),dbJ_vertical (smooth_nat (hF i) h)]
    ext z : 1
    simp [mul_assoc]
  dsimp only [Function.comp_apply]
  rw [← hW _ hx,he,cube_smul (inThree_mul hc hi (ev_entire _).continuous),map_smul,
    smul_eq_mul,multThree_cube _ _ hi]

end Ensemble

