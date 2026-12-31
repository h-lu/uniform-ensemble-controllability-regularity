module

public import Ens.Cap

/-! Joint cap approximation requests on the compact part outside an excluded disk. -/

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

variable {G H : ℝ → ℝ → ℂ} {h : ℝ → ℂ}

variable {ρ : Prop}

variable {K M : Set ℂ} {y : Dir ρ Z L m} {H : C(Z,Col L m)}

variable {a₀ γ : ℂ} {δ : ℝ}

def Safe (Z : Set ℂ) (a₀ : ℂ) (δ : ℝ) := {z : Z | δ ≤ dist z.val a₀}

theorem safe_closed (Z : Set ℂ) (a₀ δ) : IsClosed (Safe Z a₀ δ) :=
  isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)

def CapData (Z : Set ℂ) (L m : ℕ) (a₀ γ : ℂ) (δ : ℝ) :=
  {H : C(Z,Col L m) | ∀ z ∈ Safe Z a₀ δ, (invert a₀ γ z).im ≤ 2 → H z = 0}

def CapRequest (a₀ γ : ℂ) (δ : ℝ) (y : Dir ρ Z L m) (H : C(Z,Col L m)) (ε : ℝ) :=
  ∃ (A : Pol m) (q : Polynomial ℂ),
    (∀ z ∈ Safe Z a₀ δ, dist
      (mix (y.val z) A (jet L q) (invert a₀ γ z)) (H z) < ε) ∧
    ∀ z ∈ Safe Z a₀ δ, (invert a₀ γ z).im ≤ 3/2 → ‖jet L q (invert a₀ γ z)‖ < ε

theorem CapRequest.transfer {G : C(Z,Col L m)} [CompactSpace Z] {η : ℝ}
    (h : CapRequest a₀ γ δ y G η) (_hη : 0 < η) (he : dist H G + η < ε) :
    CapRequest a₀ γ δ y H ε := by
  obtain ⟨A,q,hA,hq⟩ := h
  refine ⟨A,q,fun z hz => ?_,fun z hz h => (hq z hz h).trans
    ((le_add_of_nonneg_left dist_nonneg).trans_lt he)⟩
  rw [dist_comm]
  refine (dist_triangle _ (G z) _).trans_lt ?_
  rw [dist_comm (G z)]
  exact (add_le_add (ContinuousMap.dist_apply_le_dist z) (hA z hz).le).trans_lt he

variable [CompactSpace Z]

theorem cap_req_open (a₀ γ : ℂ) (hd : 0 < δ) (H : C(Z,Col L m)) (ε : ℝ) :
    IsOpen {y : Dir ρ Z L m | CapRequest a₀ γ δ y H ε} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨A,q,hA,hq⟩
  have h : ∀ᶠ u : Dir ρ Z L m in 𝓝 y, ∀ z ∈ Safe Z a₀ δ, dist
      (mix (u.val z) A (jet L q) (invert a₀ γ z)) (H z) < ε := by
    apply compact_eventually (safe_closed _ _ _).isCompact
    intro z hz
    have hne : a₀ ≠ z.val := by
      intro e
      have hv : δ ≤ dist z.val a₀ := hz
      rw [e,dist_self] at hv
      exact hd.not_ge hv
    let F (p : Dir ρ Z L m × Z) := invert a₀ γ p.2
    let G (p : Dir ρ Z L m × Z) := mix (p.1.val p.2) A (jet L q) (F p)
    have hf : ContinuousAt F (y,z) := (inv_at hne γ).comp (x := (y,z)) (f := fun p : Dir ρ Z L m × Z => p.2.val)
      (continuous_subtype_val.comp continuous_snd).continuousAt
    have hg : ContinuousAt G (y,z) :=
      ((jets_cont _ A).continuousAt.comp hf).add
        (times_cont.continuousAt.comp (Dir.eval_cont.continuousAt.prodMk_nhds
          ((jet_cont L q).continuousAt.comp hf)))
    have ht : ∀ᶠ p in 𝓝 (y,z), dist (G p) (H p.2) < ε :=
      (hg.dist (H.continuous.comp continuous_snd).continuousAt).eventually (gt_mem_nhds (hA z hz))
    rw [nhds_prod_eq] at ht
    exact ht.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact h.mono fun _ hh => ⟨A,q,hh,hq⟩


theorem cap_req_dense (hs : SymSet ρ Z) (hg : γ ≠ 0) (hγ : ρ → ‖γ‖ < |a₀.im|)
    (hd : 0 < δ) (H : ↥(CapData Z L m a₀ γ δ)) (he : 0 < ε) :
    Dense {y : Dir ρ Z L m | CapRequest a₀ γ δ y H.val ε} := by
  have hk : IsCompact Z := isCompact_iff_compactSpace.mpr inferInstance
  let E := safePart Z a₀ δ
  have hc : IsCompact E := safe_compact hk a₀ δ
  let u := invert a₀ γ
  let W := u '' E
  have ha : a₀ ∉ E := pole_out hd _ _
  have hu : ContinuousOn u E := inv_cont ha _
  have hw : IsCompact W := hc.image_of_continuousOn hu
  have hb := back_on ha hg
  obtain ⟨f,hf,hf'⟩ := ext_col hk.isClosed.isClosedEmbedding_subtypeVal H.val.continuous
  have hf0 (w) (hw : w ∈ W) (hw' : w.im ≤ 2) : (f ∘ back a₀ γ) w = 0 := by
    obtain ⟨z,hz,rfl⟩ := hw
    rw [Function.comp_apply,back_inv hg]
    exact (hf' ⟨z,hz.1⟩).trans (H.2 _ hz.2 hw')
  intro y
  apply Metric.mem_closure_iff.mpr
  intro η hη
  obtain ⟨v,hv,hv',hy⟩ := y.extend hk hs
  obtain ⟨V,hV,h1,_,h2⟩ := half_on hw (hv.comp_continuousOn hb) (hf.comp_continuousOn hb)
    (by norm_num : (3:ℝ)/2 < 2) hf0 (lt_min he (half_pos hη))
  have h3 (z) (hz : z ∈ E) : ‖V (u z) - v z‖ < η/2 := by
    have ht := h1 (u z) (mem_image_of_mem u hz)
    rw [Function.comp_apply,back_inv hg,dist_eq_norm] at ht
    exact ht.trans_le (min_le_right _ _)
  obtain ⟨g,hg',hg1,hg2,hg3⟩ := local_symmetric_change (Z := Z) hc ha
    ((hV.comp_continuousOn hu).sub hv.continuousOn) hη h3 hγ
  let v' := v+g
  have hw' : Continuous v' := hv.add hg'
  have hs' : SymOn ρ Z v' := by
    intro h z hz
    unfold v'
    rw [Pi.add_apply,hv' h z hz,hg1 h z hz,Pi.add_apply,star_add]
  have h4 (w) (hw : w ∈ W) (h : 3/2 < w.im) : (v' ∘ back a₀ γ) w = V w := by
    obtain ⟨z,hz,rfl⟩ := hw
    unfold v'
    rw [Function.comp_apply,back_inv hg,Pi.add_apply,hg3 z hz h,Pi.sub_apply,
      Function.comp_apply,add_sub_cancel]
  obtain ⟨A,q,hA,hq⟩ := h2 _ (hw'.comp_continuousOn hb) h4 ε he
  let y' := asDir ρ Z hw'.continuousOn hs'
  refine ⟨y',⟨A,q,fun z hz => ?_,fun z hz h => hq _ ⟨mem_image_of_mem u
    (show z.val ∈ E from ⟨z.2,hz⟩),h⟩⟩,(Dir.dist_lt _ _ hη).mpr fun z => ?_⟩
  · have h := hA _ (mem_image_of_mem u (show z.val ∈ E from ⟨z.2,hz⟩))
    simp only [u,Function.comp_apply,back_inv hg,hf' z] at h
    exact h.trans_le (min_le_left _ _)
  · change dist (y.val z) (v z + g z) < η
    rw [← hy z,dist_self_add_right]
    exact hg2 _

theorem cap_generic (hs : SymSet ρ Z) (hg : γ ≠ 0) (hγ : ρ → ‖γ‖ < |a₀.im|)
    (hd : 0 < δ) :
    ∀ᶠ y : Dir ρ Z L m in residual _, ∀ H ∈ CapData Z L m a₀ γ δ,
      ∀ ε > 0, CapRequest a₀ γ δ y H ε := by
  have hr : ∀ᶠ y : Dir ρ Z L m in residual _, ∀ H : ↥(CapData Z L m a₀ γ δ),
      ∀ ε > 0, CapRequest a₀ γ δ y H.val ε :=
    generic_requests (fun _ _ _ => cap_req_open _ _ hd _ _) (fun H _ he =>
      cap_req_dense hs hg hγ hd H he)
        (fun _ _ _ _ _ hδ he h => h.transfer hδ he)
  exact hr.mono fun _ h _ hH => h ⟨_,hH⟩

end Trunc
end Ensemble

