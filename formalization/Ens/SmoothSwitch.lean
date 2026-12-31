module

public import Ens.Correction

/-! Smoothing a switch while preserving its two constant regions. -/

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

variable {θ : ℝ → ℝ} {β : ℂ → ℂ}

structure Replaces (τ : ℂ → ℝ) (θ : ℝ → ℝ) (β : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ β
  off0 : ∀ z, θ (τ z) = 0 → β z = 0
  off1 : ∀ z, θ (τ z) = 1 → β z = 1

theorem Switch.smooth (hc : Continuous τ) (h : Switch U θ) :
    ∃ β : ℂ → ℂ, Replaces τ θ β := by
  have h0 := isOpen_ne_fun (h.cont.comp hc) (continuous_const (y := 0))
  have h1 := isClosed_eq (h.cont.comp hc) (continuous_const (y := 1))
  obtain ⟨χ,hχ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) h0 h1
    (fun _ hz h => one_ne_zero ((show _ = (1:ℝ) from hz).symm.trans h))
  refine ⟨fun z => (χ z:ℂ),Complex.ofRealCLM.contDiff.comp hχ,fun z hz => ?_,fun z hz => ?_⟩
  · have h : z ∉ Function.support χ := by rw [hs]; exact fun h => h hz
    simp [Function.notMem_support.mp h]
  · simp [(he z).mp hz]

theorem switch_flat (hc : Continuous τ) (h : Switch U θ) (hβ : Replaces τ θ β)
    (hz : τ z ∉ U) :
    ((fun x => θ (τ x)) =ᶠ[𝓝 z] 0 ∧ β =ᶠ[𝓝 z] 0) ∨
    ((fun x => θ (τ x)) =ᶠ[𝓝 z] 1 ∧ β =ᶠ[𝓝 z] 1) := by
  rcases h.off _ hz with h | h
  · have he := hc.continuousAt.tendsto.eventually h
    exact .inl ⟨he,he.mono fun x hx => hβ.off0 x hx⟩
  · have he := hc.continuousAt.tendsto.eventually h
    exact .inr ⟨he,he.mono fun x hx => hβ.off1 x hx⟩

theorem switch_db (hc : Continuous τ) (h : Switch U θ) (hβ : Replaces τ θ β) :
    tsupport (db β) ⊆ τ ⁻¹' closure U := by
  apply closure_minimal _ (isClosed_closure.preimage hc)
  intro z hz
  apply subset_closure
  by_contra hn
  apply hz
  apply db_holo
  rcases switch_flat hc h hβ hn with h | h
  · exact (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq h.2
  · exact (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq h.2

theorem switch_correct (hc : Continuous τ) (h : Switch U θ) (hβ : Replaces τ θ β)
    (hr : 0 < r) (hp : Small (strip τ (r+3) (closure U)) (fun n => ev (p n))) :
    ∃ q : ℕ → Polynomial ℂ,
      Small (ball 0 r) (fun n z => ev (q n) z - β z * ev (p n) z) := by
  let b : ContDiffBump (0:ℂ) := ⟨r+1,r+2,by linarith,by linarith⟩
  let ψ := fun z => (b z : ℂ) * db β z
  have hd : ContDiff ℝ ∞ (db β) := dbJ_inf hβ.smooth 1
  have hψ : ContDiff ℝ ∞ ψ := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hd
  have hs : tsupport ψ ⊆ closedBall 0 (r+2) :=
    tsupport_mul_subset_left.trans ((tsupport_comp_subset (g := Complex.ofReal)
      Complex.ofReal_zero b).trans b.tsupport_eq.subset)
  have hs' : tsupport ψ ⊆ strip τ (r+3) (closure U) :=
    subset_inter (hs.trans (closedBall_subset_ball (by linarith)))
      (tsupport_mul_subset_right.trans (switch_db hc h hβ))
  refine smooth_correct hr (fun n => hβ.smooth.mul (ev_smooth _)) hψ hs (hp.mono hs')
    (fun n z hz => ?_)
  rw [db_mul (hβ.smooth.differentiable (by simp) _) ((ev_entire _ _).restrictScalars ℝ),
    db_holo (ev_entire _ _),mul_zero,add_zero,Pi.mul_apply]
  simp [ψ,b.one_of_mem_closedBall (ball_subset_closedBall hz)]


theorem germ_jet (p : ℕ → Polynomial ℂ) {D : Set ℂ} (ho : IsOpen D) (hz : z ∈ D)
    (hq : Small D (fun n z => ev (q n) z - β z * ev (p n) z))
    (h : β =ᶠ[𝓝 z] 0) (L : ℕ) :
    Tendsto (fun i : ℕ × ℂ => jet L (q i.1) i.2) (around z) (𝓝 0) := by
  let A := D ∩ interior {y | β y = 0}
  have ha : IsOpen A := ho.inter isOpen_interior
  have hza : z ∈ A := ⟨hz,mem_interior_iff_mem_nhds.mpr h⟩
  refine small_jet ha ?_ L z hza
  intro y hy
  refine (hq y hy.1).congr' ?_
  filter_upwards [tendsto_snd.eventually (ha.eventually_mem hy)] with i hi
  have hi' : β i.2 = 0 := interior_subset hi.2
  simp [hi']

theorem germ_sub_jet (p : ℕ → Polynomial ℂ) {D : Set ℂ} (ho : IsOpen D) (hz : z ∈ D)
    (hq : Small D (fun n z => ev (q n) z - β z * ev (p n) z))
    (h : β =ᶠ[𝓝 z] 1) (L : ℕ) :
    Tendsto (fun i : ℕ × ℂ => jet L (q i.1) i.2 - jet L (p i.1) i.2) (around z) (𝓝 0) := by
  let A := D ∩ interior {y | β y = 1}
  have ha : IsOpen A := ho.inter isOpen_interior
  have hza : z ∈ A := ⟨hz,mem_interior_iff_mem_nhds.mpr h⟩
  have h' : Small A (fun n => ev (q n - p n)) := by
    intro y hy
    refine (hq y hy.1).congr' ?_
    filter_upwards [tendsto_snd.eventually (ha.eventually_mem hy)] with i hi
    have hi' : β i.2 = 1 := interior_subset hi.2
    simp [ev,hi']
  simpa only [jet_sub] using small_jet ha h' L z hza

theorem switch_jet (hc : Continuous τ) (h : Switch U θ) (hr : 0 < r) (ho : IsOpen S)
    (hu : closure U ⊆ S) (hp : Small (strip τ (r+3) S) (fun n => ev (p n))) (L : ℕ) :
    ∃ q : ℕ → Polynomial ℂ, Small (ball 0 r)
      (fun n z => jet L (q n) z - θ (τ z) • jet L (p n) z) := by
  obtain ⟨β,hβ⟩ := h.smooth hc
  obtain ⟨q,hq⟩ := switch_correct hc h hβ hr (hp.mono (strip_mono hu))
  refine ⟨q,fun z hz => ?_⟩
  by_cases hy : τ z ∈ S
  · have hs := strip_open (r := r+3) hc ho
    have hy' : z ∈ strip τ (r+3) S :=
      ⟨ball_subset_ball (by linarith : r ≤ r+3) hz,hy⟩
    let D := ball (0:ℂ) r ∩ strip τ (r+3) S
    have hd : IsOpen D := isOpen_ball.inter hs
    have hs' : Small D (fun n => ev (q n)) := by
      intro y h
      have h0 := (hβ.smooth.continuous.tendsto y).comp
        (show Tendsto Prod.snd (around y) (𝓝 y) from tendsto_snd)
      have hh := (hq y h.1).add (h0.mul (hp y h.2))
      simpa only [Function.comp_apply,sub_add_cancel,mul_zero,add_zero] using hh
    have h0 := ((h.cont.comp hc).tendsto z).comp
      (show Tendsto Prod.snd (around z) (𝓝 z) from tendsto_snd)
    simpa only [Function.comp_apply,smul_zero,sub_zero] using
      (small_jet hd hs' L z ⟨hz,hy'⟩).sub (h0.smul (small_jet hs hp L z hy'))
  rcases switch_flat hc h hβ (fun h => hy (hu (subset_closure h))) with hf|hf
  · refine (germ_jet p isOpen_ball hz hq hf.2 L).congr' ?_
    filter_upwards [tendsto_snd.eventually hf.1] with i hi
    simp only [hi,Pi.zero_apply,zero_smul,sub_zero]
  · refine (germ_sub_jet p isOpen_ball hz hq hf.2 L).congr' ?_
    filter_upwards [tendsto_snd.eventually hf.1] with i hi
    simp only [hi,Pi.one_apply,one_smul]

end Trunc
end Ensemble

