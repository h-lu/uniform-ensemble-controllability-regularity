module

public import Ens.Strips

/-! A category slicing argument for the dense set of horizontal transitions. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval
open scoped ComplexConjugate
namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Prop}
  {A : Set E} {a b : E} {c d : ℂ} {g h : C(I,E)}

variable {P Q R : ℂ → Set E} {l r x y u v : ℝ} {S : Set ℝ}



open TopologicalSpace

theorem dense_line_of_open {U : Set ℂ} (ho : IsOpen U) (hd : Dense U) :
    ∀ᶠ y in residual ℝ, Dense {x | pt x y ∈ U} := by
  let T := countableBasis ℝ
  let _ : Countable T := (countable_countableBasis _).to_subtype
  have h : ∀ᶠ y in residual ℝ, ∀ W : T, ∃ x ∈ W.val, pt x y ∈ U := by
    apply eventually_countable_forall.mpr
    intro W
    have hw := isOpen_of_mem_countableBasis W.2
    have hne := nonempty_of_mem_countableBasis W.2
    apply residual_of_dense_open
    · simp only [ofPred_exists,ofPred_and]
      exact isOpen_iUnion fun _ =>
        isOpen_const.inter (ho.preimage (pt_cont continuous_const continuous_id))
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨z,⟨hx',hy'⟩,hz⟩ := hd.inter_open_nonempty _
      ((hw.preimage Complex.continuous_re).inter (hv.preimage Complex.continuous_im))
      ⟨pt x y,hx,hy⟩
    exact ⟨z.im,hy',z.re,hx',hz⟩
  filter_upwards [h] with y hy
  apply dense_iff_inter_open.mpr
  rintro V hv ⟨x,hx⟩
  obtain ⟨W,hW,_,hs⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp (hv.mem_nhds hx)
  obtain ⟨x,hx,hp⟩ := hy ⟨W,hW⟩
  exact ⟨x,hs hx,hp⟩

theorem dense_lines {P : ℂ → Prop} (h : ∀ᶠ z in residual ℂ, P z) :
    Dense {y | Dense {x | P (pt x y)}} := by
  obtain ⟨U,hU,hd,hp⟩ := eventually_residual.mp h
  obtain ⟨V,hV,rfl⟩ := hU.eq_iInter_nat
  apply dense_of_mem_residual
  have hh : ∀ᶠ y in residual ℝ, ∀ i, Dense {x | pt x y ∈ V i} :=
    eventually_countable_forall.mpr fun i => dense_line_of_open (hV i)
      (hd.mono (iInter_subset V i))
  filter_upwards [hh] with y hy
  have hn : Dense {x | ∀ i, pt x y ∈ V i} :=
    dense_all (fun i => (hV i).preimage (pt_cont continuous_id continuous_const)) hy
  exact hn.mono fun _ hx => hp _ (mem_iInter.mpr hx)

theorem Scheme.global (h : Scheme κ P Q R) (r : ℝ) (hr : 0 ≤ r) :
    ∃ f : C(ℂ,E), ∀ z ∈ closedBall (0:ℂ) r, f z ∈ R z := by
  have hle : -r ≤ r := neg_le_self hr
  obtain ⟨g,hg⟩ := make_row hle h.first h.middle h.incl h.nonempty h.stable h.path (-r)
  obtain ⟨H,_,hH⟩ := h.rectangle hle hle hg
  exact ⟨H,fun z hz => hH z (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (mem_closedBall_zero_iff.mp hz))) (abs_le.mp ((Complex.abs_im_le_norm _).trans
    (mem_closedBall_zero_iff.mp hz)))⟩

variable [StarAddMonoid E] [ContinuousStar E]

theorem Scheme.reflect (h : Scheme κ P Q R) (r : ℝ) (hr : 0 ≤ r)
    (g : Row (-r) r E) (hg : OnRow Q 0 g) (hrg : ∀ x, star (g x) = g x)
    (hs : ∀ z a, a ∈ R (conj z) → star a ∈ R z) :
    ∃ f : C(ℂ,E), (∀ z, f (conj z) = star (f z)) ∧
      ∀ z ∈ closedBall (0:ℂ) r, f z ∈ R z := by
  obtain ⟨H,h0,hH⟩ := h.rectangle (neg_le_self hr) hr hg
  have hr' (z : ℂ) (hz : z.im = 0) : H z = star (H (conj z)) := by
    have e : z = pt z.re 0 := Complex.ext rfl hz
    have e' : conj z = pt z.re 0 := Complex.ext rfl (by rw [Complex.conj_im,hz,neg_zero]; rfl)
    conv_lhs => rw [e,h0]
    rw [e',h0,hrg]
  let f (z : ℂ) := if 0 ≤ z.im then H z else star (H (conj z))
  have hf : Continuous f := H.continuous.if_le (H.continuous.comp Complex.continuous_conj).star
    continuous_const Complex.continuous_im fun z h => hr' z h.symm
  refine ⟨⟨f,hf⟩,fun z => ?_,fun z hz => ?_⟩
  · change f _ = star (f _)
    have he (e : z.im = 0) : star (H z) = H (conj z) :=
      by rw [hr' z e,star_star]
    simp only [f,Complex.conj_im,starRingEnd_self_apply]
    split_ifs with h₁ h₂
    · exact (he (by linarith)).symm
    · simp
    · rfl
    · linarith
  · have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp hz))
    have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp hz))
    change f z ∈ _
    unfold f
    split
    · exact hH z hx ⟨‹_›,hy.2⟩
    · exact hs _ _ (hH _ hx (by rw [Complex.conj_im]; exact ⟨by linarith,by linarith [hy.1]⟩))

end Selection
end Ensemble
