module

public import Ens.Pompeiu
public import Ens.Planar
public import Mathlib.MeasureTheory.Measure.Prod

/-! Horizontal layers of full limiting area with empty interior and connected complement. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

def rheight := range ((↑) : ℚ → ℝ)

theorem height_countable : rheight.Countable := countable_range _

theorem height_dense : Dense (im ⁻¹' rheight) :=
  (Rat.denseRange_cast (𝕜 := ℝ)).preimage (imCLM.isOpenMap (fun y => ⟨⟨0,y⟩,rfl⟩))

theorem height_null : volume (im ⁻¹' rheight) = 0 := by
  have hm := (show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ) |>.prod height_countable.measurableSet
  have he : im ⁻¹' rheight = measurableEquivRealProd ⁻¹' (univ ×ˢ rheight) := by
    ext z
    simp
  rw [he,volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,height_countable.measure_zero,mul_zero]

theorem height_lavrentiev [CompactSpace S] (h : ∀ z ∈ S, z.im ∉ rheight)
    (F : C(S,ℂ)) : F ∈ polyAlg S := by
  have hc : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have hd : Dense Sᶜ := height_dense.mono (fun z hz hz' => h z hz' hz)
  have hi : interior S = ∅ := by
    have hh := dense_iff_closure_eq.mp hd
    rw [closure_compl] at hh
    simpa using congrArg (fun s : Set ℂ => sᶜ) hh
  refine lavrentiev ⟨hd.nonempty,preconnected_compl_of_unbounded_components hc.isBounded
    (fun z hz hb => ?_)⟩ hi F
  let C := connectedComponentIn Sᶜ z
  obtain ⟨R,hR⟩ := hb.subset_closedBall 0
  have ho : IsOpen C := hc.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨p,hp,hp'⟩ := height_dense.inter_open_nonempty C ho
    ⟨z,mem_connectedComponentIn hz⟩
  let line := fun t : ℝ => (⟨t,p.im⟩ : ℂ)
  have hl : Continuous line := equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hs : range line ⊆ Sᶜ := by
    rintro _ ⟨t,rfl⟩ ht
    exact h _ ht hp'
  have hx : p ∈ range line := ⟨p.re,rfl⟩
  have hy := (isPreconnected_range hl).subset_connectedComponentIn hx hs
  rw [← connectedComponentIn_eq hp] at hy
  have hk := hR (hy (mem_range_self (|R|+1)))
  rw [mem_closedBall,dist_zero_right] at hk
  have ha : |(|R|+1)| ≤ ‖line (|R|+1)‖ := abs_re_le_norm (line (|R|+1))
  linarith [le_abs_self R,le_abs_self (|R|+1)]

def layers (T : Set ℂ) (E : Set ℝ) := T ∩ im ⁻¹' E

theorem layers_compact (hc : IsCompact T) (he : IsClosed E) : IsCompact (layers T E) :=
  hc.inter_right (he.preimage continuous_im)

theorem exists_layers (hc : IsCompact T) :
    ∃ E : ℕ → Set ℝ, (∀ n, IsCompact (E n)) ∧ (∀ n, E n ⊆ rheightᶜ) ∧
      ∀ᵐ z ∂volume.restrict T, ∀ᶠ n in atTop, z ∈ layers T (E n) := by
  let S := T \ (im ⁻¹' rheight)
  have hm : MeasurableSet S := hc.measurableSet.diff
    (height_countable.measurableSet.preimage continuous_im.measurable)
  let ε := fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))
  choose A hA hAc hμ using fun n => hm.exists_isCompact_sdiff_lt
    (μ := volume) ((measure_mono (show S ⊆ T from sdiff_subset)).trans_lt hc.measure_lt_top).ne
    (show ε n ≠ 0 by unfold ε; positivity)
  let E := fun n : ℕ => ⋃ i ∈ Finset.range (n+1), im '' A i
  refine ⟨E,fun n => (Finset.range (n+1)).finite_toSet.isCompact_biUnion
    (fun i _ => (hAc i).image continuous_im),fun n => ?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨_,z,hz,rfl⟩ := mem_iUnion.mp hi
    exact (hA i hz).2
  have hu : volume (S \ ⋃ n, A n) = 0 := by
    have ht : Tendsto ε atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion A n))).trans (hμ n).le))
  have h1 : ∀ᵐ z : ℂ, z ∉ S \ ⋃ n, A n := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hu)
  have h2 : ∀ᵐ z : ℂ, z ∉ im ⁻¹' rheight := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using height_null)
  filter_upwards [ae_restrict_mem hc.measurableSet,ae_restrict_of_ae h1,ae_restrict_of_ae h2]
    with z hz hz' hz''
  have h3 : z ∈ ⋃ n, A n := by_contra fun h => hz' ⟨⟨hz,hz''⟩,h⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h3
  filter_upwards [eventually_ge_atTop i] with n hn
  exact ⟨hz,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),z,hi,rfl⟩⟩⟩

end Ensemble

