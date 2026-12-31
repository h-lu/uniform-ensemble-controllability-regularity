module

public import Ens.Wiggle
public import Ens.Pompeiu
public import Ens.Planar

/-! Compact bands in translated graph coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

namespace Curves

def transverse (φ : ℝ → ℝ) (z : ℂ) : ℝ := z.im - φ z.re
def lifted (φ : ℝ → ℝ) (t x : ℝ) : ℂ := ⟨x,φ x + t⟩

theorem transverse_cont (hc : Continuous φ) : Continuous (transverse φ) :=
  Complex.continuous_im.sub (hc.comp Complex.continuous_re)

theorem lifted_cont (hc : Continuous φ) (t) : Continuous (lifted φ t) :=
  line_cont (hc.add continuous_const)

@[simp] theorem transverse_lift (φ t x) : transverse φ (lifted φ t x) = t := by
  simp [transverse,lifted]

@[simp] theorem lift_transverse (φ z) : lifted φ (transverse φ z) z.re = z := by
  simp [transverse,lifted]

def bands (J : Set ℝ) (φ : ℝ → ℝ) (T : Set ℝ) :=
  {z : ℂ | z.re ∈ J ∧ transverse φ z ∈ T}

theorem bands_compact {T : Set ℝ} (hJ : IsCompact J) (hc : Continuous φ) (hT : IsCompact T) :
    IsCompact (bands J φ T) := by
  let g (p : ℝ × ℝ) : ℂ := lifted φ p.2 p.1
  have hg : Continuous g :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk ((hc.comp continuous_fst).add continuous_snd))
  have he : bands J φ T = g '' (J ×ˢ T) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re,transverse φ z),hz,lift_transverse φ z⟩
    · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
      exact ⟨hx,by simpa [g] using ht⟩
  exact he ▸ (hJ.prod hT).image hg

theorem bands_full {T : Set ℝ} (hJ : IsCompact J) (hc : Continuous φ) (hT : IsCompact T) :
    IsConnected (bands J φ T)ᶜ := by
  have h := bands_compact hJ hc hT
  have hn : (bands J φ T)ᶜ.Nonempty := by
    obtain ⟨R,hR⟩ := hJ.isBounded.subset_closedBall 0
    refine ⟨⟨|R|+1,0⟩,fun h => ?_⟩
    have ha : |R|+1 ∈ closedBall (0:ℝ) R := hR h.1
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at ha
    linarith [le_abs_self R,le_abs_self (|R|+1)]
  refine ⟨hn,preconnected_compl_of_unbounded_components h.isBounded fun z hz hb => ?_⟩
  obtain ⟨R,hR⟩ := hb.subset_closedBall 0
  by_cases hj : z.re ∈ J
  · let f := lifted φ (transverse φ z)
    have hsub : range f ⊆ (bands J φ T)ᶜ := by
      rintro _ ⟨x,rfl⟩ hmem
      exact hz ⟨hj,by simpa only [f,transverse_lift] using hmem.2⟩
    have hh := (isPreconnected_range (lifted_cont hc (transverse φ z))).subset_connectedComponentIn
      (show z ∈ range f from ⟨_,lift_transverse φ z⟩) hsub
    have ha := hR (hh (mem_range_self (|R|+1)))
    rw [mem_closedBall,dist_zero_right] at ha
    have he : |(|R|+1)| ≤ ‖f (|R|+1)‖ := Complex.abs_re_le_norm (f (|R|+1))
    linarith [le_abs_self R,le_abs_self (|R|+1)]
  · let f (x : ℝ) : ℂ := ⟨z.re,x⟩
    have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hsub : range f ⊆ (bands J φ T)ᶜ := by
      rintro _ ⟨x,rfl⟩ hmem
      exact hj hmem.1
    have hh := (isPreconnected_range hf).subset_connectedComponentIn
      (show z ∈ range f from ⟨z.im,rfl⟩) hsub
    have ha := hR (hh (mem_range_self (|R|+1)))
    rw [mem_closedBall,dist_zero_right] at ha
    have he : |(|R|+1)| ≤ ‖f (|R|+1)‖ := Complex.abs_im_le_norm (f (|R|+1))
    linarith [le_abs_self R,le_abs_self (|R|+1)]

theorem graph_empty (J : Set ℝ) (φ : ℝ → ℝ) :
    interior (bands J φ {0}) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let f := fun t : ℝ => lifted φ t z.re
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_const.add continuous_id))
  have h0 : transverse φ z = 0 := (interior_subset hz).2
  have he : f 0 = z := h0 ▸ lift_transverse φ z
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ bands J φ {0} :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (mem_interior_iff_mem_nhds.mp (he.symm ▸ hz))
  obtain ⟨t,ht,hh⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hu).exists
  have : transverse φ (f t) = 0 := hh.2
  rw [show f t = _ from rfl,transverse_lift] at this
  exact ht.ne' this

theorem graph_poly (hJ : IsCompact J) (hc : Continuous φ)
    (g : C(J,ℂ)) (he : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ x : J, ‖P.eval (line φ x) - g x‖ < ε := by
  let T := bands J φ {0}
  let _ : CompactSpace T :=
    isCompact_iff_compactSpace.mp (bands_compact hJ hc isCompact_singleton)
  let proj : T → J := fun z => ⟨z.val.re,z.2.1⟩
  have h : Continuous proj := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
  obtain ⟨P,hP⟩ := approx_of_polyAlg (lavrentiev (bands_full hJ hc isCompact_singleton)
    (graph_empty _ _) ⟨g ∘ proj,g.continuous.comp h⟩) ε he
  exact ⟨P,fun x => hP ⟨line φ x,x.2,by simp [transverse,line]⟩⟩

end Curves
end Ensemble

