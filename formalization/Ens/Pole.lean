module

public import Ens.Statement
public import OpenAIPoles.Closure
public import Mathlib.Topology.MetricSpace.Contracting

/-! Local continuation of square roots inside the polynomial closure of a compact set. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology OAI.CrouzeixHilbert
open scoped ComplexConjugate Real
variable {K : Set ℂ} [CompactSpace K] {a b c w z : ℂ} {δ : ℝ}

abbrev polyAlg (K : Set ℂ) [CompactSpace K] := (polynomialFunctions K).topologicalClosure

theorem small_root (v : C(K,ℂ)) (hv : v ∈ polyAlg K) (hs : ‖v‖ ≤ 1/4) :
    ∃ u ∈ polyAlg K, ∀ z : K, (u z)^2 = 1 + v z ∧ ‖u z - 1‖ ≤ 1/4 := by
  let S := (polyAlg K : Set C(K,ℂ)) ∩ closedBall 0 (1/4)
  let F := fun x : C(K,ℂ) => (2:ℂ)⁻¹ • (v - x*x)
  have sc : IsComplete S := ((polynomialFunctions K).isClosed_topologicalClosure.inter
    isClosed_closedBall).isComplete
  have sn {x : C(K,ℂ)} (hx : x ∈ S) : ‖x‖ ≤ 1/4 := by
    simpa only [mem_closedBall,dist_zero_right] using hx.2
  have sf : MapsTo F S S := by
    intro x hx
    refine ⟨(polyAlg K).smul_mem ((polyAlg K).sub_mem hv ((polyAlg K).mul_mem hx.1 hx.1)) _,?_⟩
    rw [mem_closedBall,dist_zero_right]
    unfold F
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    have hh := norm_mul_le x x
    nlinarith [norm_sub_le v (x*x),norm_nonneg x,sn hx]
  have hf : ContractingWith (1/2) (sf.restrict F S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x) (F y) ≤ _ * dist (x.val) (y.val)
    rw [dist_eq_norm,dist_eq_norm]
    unfold F
    rw [← smul_sub,sub_sub_sub_cancel_left,norm_smul,norm_inv,Complex.norm_ofNat,
      show y.val*y.val - x.val*x.val = (y.val+x.val)*(y.val-x.val) by ring]
    norm_num
    have hh := (norm_add_le y.val x.val).trans (add_le_add (sn y.property) (sn x.property))
    have hh' := (norm_mul_le (y.val+x.val) (y.val-x.val)).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    rw [norm_sub_rev y.val x.val] at hh'
    linarith [norm_nonneg (x.val-y.val)]
  have h0 : (0 : C(K,ℂ)) ∈ S := ⟨(polyAlg K).zero_mem,mem_closedBall_self (by norm_num)⟩
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' sc sf hf h0 (edist_ne_top _ _)
  refine ⟨1+x,(polyAlg K).add_mem (polyAlg K).one_mem hx.1,fun z => ⟨?_,?_⟩⟩
  · have h := congrArg (fun f : C(K,ℂ) => f z) (show F x = x from he)
    change (2:ℂ)⁻¹ * (v z - x z * x z) = x z at h
    change (1 + x z)^2 = _
    linear_combination -2 * h
  · change ‖1 + x z - 1‖ ≤ _
    rw [add_sub_cancel_left]
    exact (x.norm_coe_le_norm z).trans (sn hx)


def HasBranch (K : Set ℂ) [CompactSpace K] (a b w : ℂ) (δ : ℝ) : Prop :=
  ∃ p ∈ polyAlg K, ∀ z : K,
    (p z)^2 * (a-z) = b-z ∧ (32*δ ≤ ‖w-z‖ → ‖p z-1‖ ≤ 1/2)

theorem branch_control {p u : ℂ} (hδ : 0 < δ) (ha : ‖a-w‖ ≤ δ) (hc : ‖c-w‖ ≤ 4*δ)
    (hz : 32*δ ≤ ‖w-z‖) (hp : ‖p-1‖ ≤ 1/2) (hu : ‖u-1‖ ≤ 1/4)
    (he : (p*u)^2 * (a-z) = c-z) : ‖p*u-1‖ ≤ 1/2 := by
  have hp' : ‖p‖ ≤ 3/2 := by linarith [norm_le_norm_sub_add p 1, norm_one (α := ℂ)]
  have h1 : ‖p*u-1‖ ≤ 1 := by
    rw [show p*u-1=p*(u-1)+(p-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [norm_nonneg p]
  have h2 : 1 ≤ ‖p*u+1‖ := by
    have h := norm_sub_le (p*u+1) (p*u-1)
    rw [show p*u+1-(p*u-1)=2 by ring,Complex.norm_ofNat] at h
    linarith
  have h3 : 31*δ ≤ ‖a-z‖ := by
    have h := norm_sub_le (a-z) (a-w)
    rw [sub_sub_sub_cancel_left] at h
    linarith
  have h4 : ‖c-a‖ ≤ 5*δ := by
    have h := norm_sub_le (c-w) (a-w)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  have h5 : (p*u-1)*(p*u+1)*(a-z) = c-a := by linear_combination he
  have h6 := congrArg norm h5
  rw [norm_mul,norm_mul] at h6
  have h7 := mul_le_mul (le_mul_of_one_le_right (norm_nonneg (p*u-1)) h2)
    h3 (by positivity) (by positivity)
  nlinarith

theorem branch_step (hne : K.Nonempty) (hk : IsConnected Kᶜ) (hb : b ∉ K)
    (hδ : 0 < δ) (ha : ‖a-w‖ ≤ δ) (hc : ‖c-w‖ ≤ 4*δ)
    (hd : ∀ z : K, 4 * ‖c-b‖ ≤ ‖b-z‖) (hp : HasBranch K a b w δ) :
    HasBranch K a c w δ := by
  let v := (c-b) • compactCauchyKernel K ⟨b,hb⟩
  have hv : v ∈ polyAlg K := (polyAlg K).smul_mem
    (compactCauchyKernel_mem_polynomialClosure hne hk _) _
  have hne' (z : K) : b-z.val ≠ 0 := sub_ne_zero.mpr (fun h => hb (h.symm ▸ z.property))
  have hs : ‖v‖ ≤ 1/4 := by
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro z
    change ‖(c-b) * (b-z.val)⁻¹‖ ≤ _
    rw [norm_mul,norm_inv,← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr (hne' z))]
    linarith [hd z]
  obtain ⟨u,hu,he⟩ := small_root v hv hs
  obtain ⟨p,hp,h⟩ := hp
  refine ⟨p*u,(polyAlg K).mul_mem hp hu,fun z => ?_⟩
  have h1 : (p z * u z)^2 * (a-z) = c-z := by
    rw [mul_pow,mul_right_comm,(h z).1,(he z).1]
    change (b-z.val)*(1+(c-b)*(b-z.val)⁻¹) = _
    have h' := hne' z
    field_simp
    ring
  exact ⟨h1,fun hz => branch_control hδ ha hc hz ((h z).2 hz) (he z).2 h1⟩


theorem pole_branch (hne : K.Nonempty) (hk : IsConnected Kᶜ) (w : ℂ)
    (hi : w ∉ interior K) (hδ : 0 < δ) :
    ∃ a b : ℂ, ‖a-w‖ ≤ δ ∧ 3*δ ≤ ‖b-w‖ ∧ ‖b-w‖ ≤ 4*δ ∧ HasBranch K a b w δ := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hd : w ∈ closure Kᶜ := by rwa [closure_compl,mem_compl_iff]
  obtain ⟨a,ha',ha⟩ := Metric.mem_closure_iff.mp hd δ hδ
  rw [dist_comm] at ha
  rw [dist_eq_norm] at ha
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall w
  let t := w + ((|R|+4*δ:ℝ):ℂ)
  have ht : ‖t-w‖ = |R|+4*δ := by
    unfold t
    rw [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have ht' : t ∈ Kᶜ := by
    intro h
    have hm := hR h
    rw [mem_closedBall,dist_eq_norm,ht] at hm
    linarith [le_abs_self R]
  refine ⟨a,?_⟩
  by_contra! hn
  let P := fun b : ℂ => ‖b-w‖ < 3*δ ∧ HasBranch K a b w δ
  have he (b c : ℂ) (hb : b ∉ K) (hb' : ‖c-b‖ < δ)
      (hr : ∀ z : K, 4 * ‖c-b‖ ≤ ‖b-z‖) (hp : P b) : P c := by
    have hc' : ‖c-w‖ ≤ 4*δ := by
      have h := norm_sub_le (c-b) (w-b)
      rw [sub_sub_sub_cancel_right,norm_sub_rev w b] at h
      linarith [hp.1]
    have hh := branch_step hne hk hb hδ ha.le hc' hr hp.2
    exact ⟨lt_of_not_ge fun h => hn c ha.le h hc' hh,hh⟩
  have hv (b : ℂ) (hb : b ∈ Kᶜ) : ∀ᶠ c in 𝓝[Kᶜ] b, P b ↔ P c := by
    obtain ⟨r,hr,hrb⟩ := isOpen_iff.mp hc.isClosed.isOpen_compl b hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds b (lt_min hδ (show 0 < r/5 by positivity)))] with c hc' hcb
    rw [mem_ball,dist_eq_norm,lt_min_iff] at hcb
    have hm (z : K) : r ≤ ‖b-z.val‖ := by
      rw [norm_sub_rev,← dist_eq_norm]
      exact le_of_not_gt fun h => hrb (mem_ball.mpr h) z.property
    refine ⟨he b c hb hcb.1 (fun z => by linarith [hm z,hcb.2]),he c b hc' ?_ ?_⟩
    · rw [norm_sub_rev]; exact hcb.1
    · intro z
      have h' := norm_sub_le (b-c) (z.val-c)
      rw [sub_sub_sub_cancel_right,norm_sub_rev z.val c] at h'
      rw [norm_sub_rev b c] at h' ⊢
      linarith [hm z,hcb.2]
  have hh := hk.isPreconnected.induction₂ (fun b c => P b ↔ P c) hv
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ha' ht'
  have hp : P a := by
    refine ⟨by linarith,1,(polyAlg K).one_mem,fun z => ?_⟩
    simp
  have h := (hh.mp hp).1
  linarith [abs_nonneg R]

end Ensemble

