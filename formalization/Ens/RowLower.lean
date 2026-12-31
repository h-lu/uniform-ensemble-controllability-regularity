module

public import Ens.Probe

/-! The full row obstruction and sharp arithmetic of the lower bound in Theorem D. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {d m j s l : ℕ} {U V : Set ℂ} {z : ℂ}

open Metric Filter Topology
open scoped ContDiff
variable {F : RowField d m} {q k : ℕ} {K : Set ℂ} {α : ℝ}

/-- A consequence of either density hypothesis. Local convergence in area is
required for the antiholomorphic derivatives of orders zero through q. -/
def LocalJetDense (q : ℕ) (F : RowField d m) (U : Set ℂ) : Prop :=
  ∀ T ⊆ U, IsCompact T → ∀ H : Fin d → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (H i)) →
    ∃ p : ℕ → Fin m → Polynomial ℂ, ∀ i, SmallJets q T
      (fun n => H i - rowProduct F (polyCol (p n)) i)

theorem dbJ_cont (ho : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ s f U) (hj : j ≤ s) :
    ContinuousOn (dbJ j f) U :=
  (dbJ_smooth (k := 0) (j := j) ho hf (by omega)).continuousOn

theorem test_sum_tends_zero (h : CoeffPatch U K) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hK : closedBall a r ⊆ K) {c : StackIndex d j → ℂ → ℂ} (hc : ∀ b, JetCoeff U K k α (c b))
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ closedBall a (r/2)) (hj : j ≤ s)
    (hq : j ≤ k + q + if α = 1 then 1 else 0)
    {u : ℕ → Fin d → ℂ → ℂ} (hg : ∀ n i, ContDiffOn ℝ s (u n i) U)
    (hu : ∀ i, SmallJets q (closedBall a r) (fun n => u n i)) :
    Tendsto (fun n => ∫ z, f z * rowExpression c (u n) z) atTop (𝓝 0) := by
  let I (b : StackIndex d j) (n : ℕ) (z : ℂ) := f z * c b z * dbJ b.1.val (u n b.2) z
  have hbs (b : StackIndex d j) : b.1.val ≤ s := (Nat.le_of_lt_succ b.1.isLt).trans hj
  have hfu := hs.trans ((closedBall_subset_closedBall (by linarith : r/2 ≤ r)).trans (hK.trans h.sub))
  have hi (n) (b) : Integrable (I b n) := by
    refine integrable_patch hfc hfu ((hf.continuous.continuousOn.mul
      (hc b).1.continuousOn).mul (dbJ_cont h.opened (hg n b.2) (hbs b))) ?_
    intro z hz
    simp only [I,image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  have hf' : JetCoeff U K k α f := jetCoeff_lower h
    ((hf.of_le (by simp : (↑(k+1) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffOn)
    (Nat.lt_succ_self _)
  have ht (b) (_ : b ∈ Finset.univ) : Tendsto (fun n => ∫ z, I b n z) atTop (𝓝 0) :=
    tested_limit h hr hK (hf'.mul h (hc b)) (tsupport_mul_subset_left.trans hs)
      (fun n => hg n b.2) (hu b.2) (hbs b) ((Nat.le_of_lt_succ b.1.isLt).trans hq)
  have hsum := tendsto_finsetSum Finset.univ ht
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr (fun n => ?_)
  rw [← integral_finsetSum (f := fun b => I b n) _ (fun b _ => hi n b)]
  simp only [I,rowExpression,Finset.mul_sum,mul_assoc]

theorem jet_annihilates (h : CoeffPatch U K) (hf : SmoothRows s F U) (hd : LocalJetDense q F U)
    (hj : j ≤ s) (hq : j ≤ k + q + if α = 1 then 1 else 0)
    {c : StackIndex d j → ℂ → ℂ} (hc : ∀ b, JetCoeff U K k α (c b))
    (hV : V ⊆ interior K) (ho : IsOpen V) (he : ∀ z ∈ V, (∑ b, c b z • stackRows F j z b) = 0)
    {a : ℂ} (ha : a ∈ V) {H : Fin d → ℂ → ℂ} (hH : ∀ i, ContDiff ℝ ∞ (H i)) :
    rowExpression c H a = 0 := by
  obtain ⟨r,hr,hR⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  have hrK := hR.trans (hV.trans interior_subset)
  have ht := hrK.trans h.sub
  have ht' : ball a (r/2) ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans ht)
  have hh (i) : ContDiffOn ℝ s (H i) U := ((hH i).of_le (by simp)).contDiffOn
  have hc' : ContinuousOn (rowExpression c H) U := continuousOn_finsetSum _ fun b _ =>
    (hc b).1.continuousOn.mul (dbJ_cont h.opened (hh b.2) ((Nat.le_of_lt_succ b.1.isLt).trans hj))
  apply detect_value isOpen_ball (mem_ball_self (half_pos hr)) (hc'.mono ht')
  intro f hfs hfc hfu
  obtain ⟨p,hp⟩ := hd _ ht (isCompact_closedBall _ _) H hH
  let w n := rowProduct F (polyCol (p n))
  let u n i := H i - w n i
  have hw (n i) : ContDiffOn ℝ s (w n i) U :=
    smooth_product h.opened hf (polyCol_holo _).differentiableOn i
  have hu (n i) : ContDiffOn ℝ s (u n i) U := (hh i).sub (hw n i)
  have htend := test_sum_tends_zero h hr hrK hc hfs hfc
    (hfu.trans ball_subset_closedBall) hj hq hu hp
  have hh' (n : ℕ) (z : ℂ) : f z * rowExpression c (u n) z = f z * rowExpression c H z := by
    by_cases hz : z ∈ tsupport f
    · have hzV := hR (closedBall_subset_closedBall (by linarith : r/2 ≤ r)
        (ball_subset_closedBall (hfu hz)))
      have hzU := h.sub (interior_subset (hV hzV))
      have h0 : rowExpression c (w n) z = 0 := expression_product h.opened hf hj _ hzU (he z hzV)
      congr 1
      calc
        rowExpression c (u n) z = rowExpression c H z - rowExpression c (w n) z := by
          simp only [rowExpression,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by
            rw [← mul_sub]
            exact congrArg _ (dbJ_sub h.opened (hh b.2) (hw n b.2)
              ((Nat.le_of_lt_succ b.1.isLt).trans hj) hzU)
        _ = _ := by rw [h0,sub_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  simp_rw [hh'] at htend
  exact tendsto_nhds_unique tendsto_const_nhds htend


theorem full_row_somewhere (h : CoeffPatch U K) (hi : (interior K).Nonempty)
    (hf : ∀ i b, JetCoeff U K s α (F i b)) (hd : LocalJetDense q F U)
    (hj : j ≤ s) (hq : j ≤ s - j + q + if α = 1 then 1 else 0) :
    ∃ a ∈ U, d * (j+1) ≤ cRank (stack F j a) := by
  by_contra! hb
  obtain ⟨V,hV,hVo,hVn,c,hc,he⟩ := jet_relation h hi hf hj
    (fun z hz => hb z (h.sub (interior_subset hz)))
  obtain ⟨z,hz⟩ := hVn
  obtain ⟨t,ht⟩ := (he z hz).2
  have h0 := jet_annihilates h (fun i b => (hf i b).1) hd hj hq hc hV hVo
    (fun x hx => (he x hx).1) hz (probe_smooth z t)
  rw [probe_expression] at h0
  exact ht h0

theorem LocalJetDense.localArea (h : LocalJetDense q F U) (ho : IsOpen U) (hf : SmoothRows s F U) :
    LocalAreaDense F U := by
  intro K hK hk f hc _ _ η hη
  obtain ⟨p,hp⟩ := h K hK hk (fun _ => f) (fun _ => hc)
  have he : ∀ᶠ n in atTop, ∀ i, areaNorm K (f - rowProduct F (polyCol (p n)) i) < η :=
    eventually_all.mpr fun i => (hp i 0 (Nat.zero_le _)).eventually (gt_mem_nhds hη)
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨p n,fun T hT ht i => ?_⟩
  have hh := (hc.continuous.continuousOn.sub
    (smooth_product ho hf (polyCol_holo (p n)).differentiableOn i).continuousOn).mono hK
  have h1 := setIntegral_mono_set (μ := volume) (hh.norm.integrableOn_compact hk)
    (ae_of_all _ fun x => norm_nonneg _) (Filter.Eventually.of_forall (fun _ hx => hT hx))
  refine le_trans (le_of_eq ?_) (h1.trans (hn i).le)
  exact integral_congr_ae (ae_of_all _ fun _ => norm_sub_rev _ _)

theorem local_jet_lower {Q : Set ℂ} {A : ℂ → Mat ℂ d m} (hi : (interior Q).Nonempty)
    (hd : 0 < d) (hq : q ≤ s)
    (hf : Regular Q s α (Q.domRestrict A)) (h : LocalJetDense q (entryRows A) (interior Q)) :
    columnCount d s q α ≤ m := by
  let t := (s + q + if α = 1 then 1 else 0) / 2
  have ht : t ≤ s := by unfold t; split <;> omega
  have ht' : t ≤ s - t + q + if α = 1 then 1 else 0 := by unfold t; split <;> omega
  obtain ⟨K,hK,hKi,hA⟩ := regular_patch hf hi
  have hr : SmoothRows s (entryRows A) (interior Q) := fun i b => (hA i b).1
  obtain ⟨a,ha,hc⟩ := full_row_somewhere hK hKi hA h ht ht'
  have hb := stack_below_width hd isOpen_interior ha hr ht (h.localArea isOpen_interior hr)
  change d * (t+1) + (s-t+1) ≤ m
  omega

end Ensemble

