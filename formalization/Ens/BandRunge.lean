module

public import Ens.LocalZero

/-! Scalar polynomials near two disjoint families of bands. -/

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

theorem runge_seq {h : ℂ → ℂ} (hk : IsCompact Z) (hZ : IsConnected Zᶜ)
    (ho : IsOpen D) (hs : Z ⊆ D) (hf : DifferentiableOn ℂ h D) :
    ∃ p : ℕ → Polynomial ℂ, Small (interior Z) (fun n z => ev (p n) z - h z) := by
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hk
  let a : C(Z,ℂ) := ⟨_,(hf.continuousOn.mono hs).domRestrict⟩
  have hA := runge_mem hZ ho hs hf a (fun _ => rfl)
  choose p hp using fun n : ℕ => approx_of_polyAlg hA (1/(↑n+1)) (by positivity)
  refine ⟨p,small_of_uniform (Subset.refl _) fun ε he => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds he)] with n hn
  exact fun z hz => (hp n ⟨z,hz⟩).trans hn

theorem binary_runge {A B : Set ℂ} (hk : IsCompact Z) (hZ : IsConnected Zᶜ)
    (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B) (hs : Z ⊆ A ∪ B) :
    ∃ p : ℕ → Polynomial ℂ, Small (interior Z ∩ A) (fun n => ev (1-p n)) ∧
      Small (interior Z ∩ B) (fun n => ev (0-p n)) := by
  let h := A.indicator (1 : ℂ → ℂ)
  have e1 (z : ℂ) (hz : z ∈ A) : h =ᶠ[𝓝 z] 1 :=
    (ha.eventually_mem hz).mono fun _ hx => indicator_of_mem hx _
  have e0 (z : ℂ) (hz : z ∈ B) : h =ᶠ[𝓝 z] 0 :=
    (hb.eventually_mem hz).mono fun _ hx => indicator_of_notMem
      (fun h => disjoint_left.mp hd h hx) _
  have hf : DifferentiableOn ℂ h (A ∪ B) := by
    intro z hz
    rcases hz with hz | hz
    · exact ((differentiableAt_const (𝕜 := ℂ) (1 : ℂ)).congr_of_eventuallyEq
        (e1 z hz)).differentiableWithinAt
    · exact ((differentiableAt_const (𝕜 := ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (e0 z hz)).differentiableWithinAt
  obtain ⟨p,hp⟩ := runge_seq hk hZ (ha.union hb) hs hf
  refine ⟨p,fun z hz => ?_,fun z hz => ?_⟩
  · have ht := (hp z hz.1).neg
    rw [neg_zero] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_snd.eventually (e1 z hz.2)] with i hi
    simp [ev,hi]
  · have ht := (hp z hz.1).neg
    rw [neg_zero] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_snd.eventually (e0 z hz.2)] with i hi
    simp [ev,hi]

theorem margin {U : Set ℝ} (hs : IsClosed S) (ho : IsOpen U) (hu : S ⊆ U) :
    ∃ V W : Set ℝ, IsOpen V ∧ IsOpen W ∧ S ⊆ V ∧ closure V ⊆ W ∧ closure W ⊆ U := by
  obtain ⟨W,hw,hsw,hwu⟩ := normal_exists_closure_subset hs ho hu
  obtain ⟨V,hv,hsv,hvw⟩ := normal_exists_closure_subset hs hw hsw
  exact ⟨V,W,hv,hw,hsv,hvw,hwu⟩

def strip (τ : ℂ → ℝ) (r : ℝ) (S : Set ℝ) := ball (0:ℂ) r ∩ τ ⁻¹' S

theorem strip_open (hc : Continuous τ) (hs : IsOpen S) : IsOpen (strip τ r S) :=
  isOpen_ball.inter (hs.preimage hc)

theorem strip_mono (h : S ⊆ T) : strip τ r S ⊆ strip τ r T :=
  inter_subset_inter_right _ (preimage_mono h)

theorem band_seq (hc : Continuous φ) (r : ℝ) (hs : IsClosed S) (ht : IsClosed T)
    (hd : Disjoint S T) :
    ∃ U V W Y : Set ℝ, IsOpen U ∧ IsOpen V ∧ S ⊆ U ∧ T ⊆ V ∧
      IsOpen W ∧ IsOpen Y ∧ closure U ⊆ W ∧ closure V ⊆ Y ∧ ∃ p : ℕ → Polynomial ℂ,
        Small (strip (transverse φ) r W) (fun n => ev (1-p n)) ∧
        Small (strip (transverse φ) r Y) (fun n => ev (0-p n)) := by
  obtain ⟨A,B,ha,hb,hsa,htb,hab⟩ := normal_separation hs ht hd
  obtain ⟨U,W,hu,hw,hsu,huw,hwa⟩ := margin hs ha hsa
  obtain ⟨V,Y,hv,hy,htv,hvy,hyb⟩ := margin ht hb htb
  let τ := transverse φ
  have hτ := transverse_cont hc
  let Q := closedBall (0:ℂ) r
  have hQ : IsCompact Q := isCompact_closedBall _ _
  let J := Complex.re '' Q
  let D := (τ '' Q) ∩ (closure W ∪ closure Y)
  let K := bands J φ D
  have hJ : IsCompact J := hQ.image Complex.continuous_re
  have hD : IsCompact D := (hQ.image hτ).inter_right (isClosed_closure.union isClosed_closure)
  have hK := bands_compact hJ hc hD
  have hf := bands_full hJ hc hD
  have hsub : K ⊆ τ ⁻¹' A ∪ τ ⁻¹' B := fun _ hz =>
    (hz.2.2).elim (fun h => .inl (hwa h)) (fun h => .inr (hyb h))
  obtain ⟨p,h1,h0⟩ := binary_runge hK hf (ha.preimage hτ) (hb.preimage hτ)
    (hab.preimage τ) hsub
  have hki : strip τ r (W ∪ Y) ⊆ interior K := by
    apply interior_maximal _ (strip_open hτ (hw.union hy))
    intro z hz
    have hq : z ∈ Q := ball_subset_closedBall hz.1
    exact ⟨mem_image_of_mem _ hq,mem_image_of_mem _ hq,
      union_subset_union subset_closure subset_closure hz.2⟩
  exact ⟨U,V,W,Y,hu,hv,hsu,htv,hw,hy,huw,hvy,p,h1.mono (fun _ hz =>
    ⟨hki ⟨hz.1,.inl hz.2⟩,hwa (subset_closure hz.2)⟩),h0.mono (fun _ hz =>
    ⟨hki ⟨hz.1,.inr hz.2⟩,hyb (subset_closure hz.2)⟩)⟩

end Trunc
end Ensemble

