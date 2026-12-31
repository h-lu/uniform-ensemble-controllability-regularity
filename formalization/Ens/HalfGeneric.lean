module

public import Ens.AxisSpan

/-! Taking generic directions for upper-half requests and reflecting them. -/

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

def Upper (ρ : Prop) (Z : Set ℂ) (L m : ℕ) :=
  {H : C(Z,Col L m) | ∃ b : ℝ, (ρ → 0 < b) ∧ ∀ z : Z, z.val.im ≤ b → H z = 0}

def Req (y : Dir ρ Z L m) (H : C(Z,Col L m)) (ε : ℝ) :=
  ∃ (A : Pol m) (c : C(ℂ,Jet L)), ∀ z : Z, dist (mixMap y A c z) (H z) < ε

theorem reflect_upper (hs : SymSet ρ Z) (V v : ℂ → Col L m)
    (hc : Continuous V) (hv : Continuous v) (hV : SymOn ρ Z V)
    (h : ∀ z ∈ Z, dist (v z) (V z) < ε) (ha : ρ → a = 0)
    (h0 : ∀ z ∈ Z, z.im ≤ a → v z = V z) :
    ∃ w : ℂ → Col L m, Continuous w ∧ SymOn ρ Z w ∧ (∀ z ∈ Z, dist (w z) (V z) < ε) ∧
      ∀ z ∈ Z, a < z.im → w z = v z := by
  by_cases hρ : ρ
  · let w := fun z => v z + star (v (conj z) - V (conj z))
    have he (z) (hz : z ∈ Z) (hg : a ≤ z.im) : w z = v z := by
      have he : (conj z).im ≤ a := by rw [Complex.conj_im]; linarith [ha hρ]
      simp [w,h0 _ (hs hρ _ hz) he]
    have hw : SymOn ρ Z w := by
      intro _ z hz
      simp only [w,star_add,star_sub,star_star,starRingEnd_self_apply,hV hρ z hz]
      abel
    refine ⟨w,by unfold w; exact hv.add (continuous_star.comp
      ((hv.comp continuous_star).sub (hc.comp continuous_star))),hw,fun z hz => ?_,
      fun z hz h => he z hz h.le⟩
    rcases le_total a z.im with h'|h'
    · rw [he _ hz h']; exact h _ hz
    have hh : a ≤ (conj z).im := by rw [Complex.conj_im]; linarith [ha hρ]
    have h1 := h _ (hs hρ z hz)
    rw [← he _ (hs hρ z hz) hh,hw hρ _ hz,hV hρ _ hz,dist_star_star] at h1
    exact h1
  · exact ⟨v,hv,fun h => (hρ h).elim,h,fun _ _ _ => rfl⟩

variable [CompactSpace Z]

theorem upper_dense (hs : SymSet ρ Z) (H : ↥(Upper ρ Z L m)) (he : 0 < ε) :
    Dense {y : Dir ρ Z L m | Req y H.val ε} := by
  have hk : IsCompact Z := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨b,hb,hH⟩ := H.2
  let a := if ρ then 0 else b-1
  have ha : ρ → a = 0 := fun h => ite_eq_left h
  have hab : a < b := by unfold a; split; exact hb ‹ρ›; linarith
  obtain ⟨h,hc,hh⟩ := ext_col hk.isClosed.isClosedEmbedding_subtypeVal H.val.continuous
  intro y
  apply Metric.mem_closure_iff.mpr
  intro δ hd
  obtain ⟨V,hV,hV',hy⟩ := y.extend hk hs
  obtain ⟨v,hv,hv',hv0,hh'⟩ := half_mux hk hV hc hab
    (fun z hz h' => (hh ⟨z,hz⟩).trans (hH _ h')) (lt_min he hd)
  obtain ⟨w,hw,hw',hw1,hw2⟩ := reflect_upper hs V v hV hv hV' hv' ha (fun z _ => hv0 z)
  obtain ⟨A,p,hA,_⟩ := hh' w hw.continuousOn hw2 1 zero_lt_one
  refine ⟨asDir ρ Z hw.continuousOn hw',⟨A,⟨_,jet_cont _ p⟩,fun z => ?_⟩,
    (Dir.dist_lt _ _ hd).mpr fun z => ?_⟩
  · rw [← hh z]
    exact (hA z z.2).trans_le (min_le_left _ _)
  · rw [← hy z,dist_comm]
    exact (hw1 z z.2).trans_le (min_le_right _ _)

theorem mixMap_cont (A : Pol m) (c : C(ℂ,Jet L)) :
    Continuous (fun y : Dir ρ Z L m => mixMap y A c) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((jets_cont _ _).comp (continuous_subtype_val.comp continuous_snd)).add
    (times_cont_on Dir.eval_cont (c.continuous.comp (continuous_subtype_val.comp continuous_snd)))

theorem req_open (H : C(Z,Col L m)) (he : 0 < ε) :
    IsOpen {y : Dir ρ Z L m | Req y H ε} := by
  unfold Req
  simp_rw [← ContinuousMap.dist_lt_iff he]
  exact open_exists_fixed _ fun A => open_exists_fixed _ fun c =>
    isOpen_lt ((mixMap_cont A c).dist continuous_const) continuous_const

theorem upper_generic (hs : SymSet ρ Z) :
    ∀ᶠ y : Dir ρ Z L m in residual _, ∀ H ∈ Upper ρ Z L m, CanApprox ∅ y H := by
  have h : ∀ᶠ y : Dir ρ Z L m in residual _, ∀ H : ↥(Upper ρ Z L m),
      ∀ ε > 0, Req y H.val ε := by
    refine generic_requests (fun _ _ he => req_open _ he)
      (fun _ _ he => upper_dense hs _ he) ?_
    rintro y H G ε δ hd he ⟨A,c,h⟩
    refine ⟨A,c,fun z => (dist_triangle _ (G.val z) _).trans_lt ?_⟩
    have h1 : dist (G.val z) (H.val z) ≤ dist G.val H.val := ContinuousMap.dist_apply_le_dist z
    rw [dist_comm G.val] at h1
    rw [add_comm]
    exact (add_le_add h1 (h z).le).trans_lt he
  filter_upwards [h] with y hy
  intro H hH ε he
  obtain ⟨A,c,h⟩ := hy ⟨H,hH⟩ ε he
  exact ⟨A,c,eqOn_empty _ _,h⟩

end Trunc
end Ensemble

