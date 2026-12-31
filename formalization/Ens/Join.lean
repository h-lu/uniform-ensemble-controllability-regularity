module

public import Ens.SmoothSwitch

/-! Approximation of a finite model by choosing just one scalar sequence. -/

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

theorem switch_col (hc : Continuous τ) {θ : ℝ → ℝ} (h : Switch U θ) (hr : 0 < r)
    (ho : IsOpen S) (hu : closure U ⊆ S) (hp : Small (strip τ (r+3) S) (fun n => ev (p n)))
    (L : ℕ) (P : Pol m) :
    ∃ A : ℕ → Pol m, Small (ball 0 r)
      (fun n z => jets L (A n) z - times (θ (τ z) • jets L P z) (jet L (p n) z)) := by
  have hi (j : Fin m) : Small (strip τ (r+3) S) (fun n => ev (P j * p n)) := by
    intro z hz
    have h0 := ((ev_entire (P j)).continuous.tendsto z).comp
      (show Tendsto Prod.snd (around z) (𝓝 z) from tendsto_snd)
    simpa only [ev,eval_mul,Function.comp_apply,mul_zero] using h0.mul (hp z hz)
  choose A hA using fun j => switch_jet hc h hr ho hu (hi j) L
  refine ⟨fun n j => A j n,fun z hz => tendsto_pi_nhds.mpr fun j => ?_⟩
  simpa only [jets,times,jet_mul,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,prod_smul] using
    hA j z hz

theorem Model.join (hm : Model τ U L v) (hc : Continuous τ) (hr : 0 < r)
    (ho : IsOpen S) (hu : closure U ⊆ S) (hp : Small (strip τ (r+3) S) (fun n => ev (p n))) :
    ∃ A : ℕ → Pol m, Small (ball 0 r) (fun n z => jets L (A n) z - times (v z) (jet L (p n) z)) := by
  induction hm with
  | atom h P => exact switch_col hc h hr ho hu hp L P
  | add _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    refine ⟨fun n => A n+B n,?_⟩
    simpa only [jets_add,Pi.add_apply,times_add,add_sub_add_comm] using hA.add hB

theorem join_models {V W Y : Set ℝ} {w : ℂ → Col L m} (hm : Model τ U L v)
    (hn : Model τ V L w) (hc : Continuous τ) (hr : 0 < r) (ho : IsOpen W)
    (hy : IsOpen Y) (hu : closure U ⊆ W) (hv : closure V ⊆ Y)
    (hp : Small (strip τ (r+3) W) (fun n => ev (1-p n)))
    (hq : Small (strip τ (r+3) Y) (fun n => ev (0-p n))) :
    ∃ A : ℕ → Pol m, Small (ball 0 r)
      (fun n z => jets L (A n) z + times (v z + w z) (jet L (p n) z) - v z) := by
  obtain ⟨A,hA⟩ := hm.join hc hr ho hu hp
  obtain ⟨B,hB⟩ := hn.join hc hr hy hv hq
  refine ⟨fun n => A n + B n,?_⟩
  convert hA.add hB using 1
  funext n z
  rw [jets_add,jet_sub,jet_sub,times_sub,times_sub,times_one,jet_zero,times_zero,times_add]
  abel

theorem small_neg (hq : Small D (fun n => ev (0-p n))) :
    Small D (fun n => ev (p n)) := by
  intro z hz
  simpa only [ev,eval_sub,eval_zero,eval_neg,zero_sub,neg_neg,neg_zero] using (hq z hz).neg

theorem joined {H V : ℂ → Col L m} (hc : Continuous φ) (hr : 0 < r) (hs : S.Finite)
    (ht : T.Finite) (hd : Disjoint S (T ∪ Iic a))
    (hh : Approximates (transverse φ) Z H ε S)
    (hv : Approximates (transverse φ) Z (V-H) ε T) :
    ∃ u v : ℂ → Col L m, Continuous u ∧ Continuous v ∧
      (∀ z ∈ Z, dist (u z) (H z) < ε) ∧ (∀ z ∈ Z, dist (v z) (V z) < ε+ε) ∧
      ∃ (A : ℕ → Pol m) (p : ℕ → Polynomial ℂ),
        Small (ball 0 r) (fun n z => jets L (A n) z + times (v z) (jet L (p n) z) - u z) ∧
        Small (strip (transverse φ) r (Iic a)) (fun n => jet L (p n)) := by
  obtain ⟨U,V',W,Y,hu,hv',hsu,htv,hw,hy,hu',hv'',p,hp,hq⟩ :=
    band_seq hc (r+3) hs.isClosed (ht.isClosed.union isClosed_Iic) hd
  obtain ⟨v,hv1,hv2⟩ := hh U hu hsu
  obtain ⟨w,hw1,hw2⟩ := hv V' hv' (subset_union_left.trans htv)
  have hτ := transverse_cont hc
  obtain ⟨A,hA⟩ := join_models hv1 hw1 hτ hr hw hy hu' hv'' hp hq
  refine ⟨v,v+w,hv1.cont hτ,(hv1.cont hτ).add (hw1.cont hτ),hv2,fun z hz => ?_,A,p,hA,
    (small_jet (strip_open hτ hy) (small_neg hq) L).mono ?_⟩
  · have h := (dist_add_add_le _ _ _ _).trans_lt (add_lt_add (hw2 z hz) (hv2 z hz))
    rwa [Pi.sub_apply,sub_add_cancel,add_comm (w z)] at h
  · exact fun z hz => ⟨ball_subset_ball (by linarith : r ≤ r+3) hz.1,
      hv'' (subset_closure (htv (.inr hz.2)))⟩

end Trunc
end Ensemble

