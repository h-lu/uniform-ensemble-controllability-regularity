module

public import Ens.Cube
public import Ens.Thin
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Positive smooth vertical weights and their area limits. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

structure Trial (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  pos : ∀ y, 0 < w y
  le : ∀ y, w y ≤ 1

theorem Trial.cont (h : Trial w) : Continuous (vertical w) :=
  (vertical_smooth h.smooth).continuous

theorem Trial.bound (h : Trial w) (z : ℂ) : ‖vertical w z‖ ≤ 1 := by
  rw [vertical,norm_real,Real.norm_eq_abs,abs_of_pos (h.pos _)]
  exact h.le _

def trials (T : Set ℂ) : Set (Three T) :=
  {u | ∃ w : ℝ → ℝ, Trial w ∧ u = cube T (vertical w)}

def slice (E : Set ℝ) (f : ℂ → ℂ) := (im ⁻¹' E).indicator f

theorem slice_mem (he : IsClosed E) (hf : InThree T f) : InThree T (slice E f) :=
  hf.indicator (he.preimage continuous_im).measurableSet.nullMeasurableSet

theorem slice_trial (hc : IsCompact T) (he : IsClosed E) (hw : Trial w) :
    cube T (slice E (vertical w)) ∈ closure (trials T) := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε (n) : 0 < ε n := by unfold ε; positivity
  have hε' (n) : ε n ≤ 1 := by
    rw [show ε n = 1/((n:ℝ)+1) from rfl]
    exact div_le_self (by norm_num) (by simp)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφ' hs hv using fun n =>
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening he
      (self_subset_thickening (hε n) E)
  let b := fun n y => w y * ((1-ε n)*φ n y+ε n)
  have hb (n : ℕ) : Trial (b n) := by
    refine ⟨hw.smooth.mul ((contDiff_const.mul (hφ n)).add contDiff_const),
      fun y => ?_,fun y => ?_⟩
    · exact mul_pos (hw.pos _) (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hε' n))
        (hφ' n (mem_range_self y)).1) (hε n))
    · refine (mul_le_of_le_one_left ?_ (hw.le y)).trans ?_
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hε' n))
          (hφ' n (mem_range_self y)).1) (hε n).le
      · linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hε' n))
          (hφ' n (mem_range_self y)).2]
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => cube T (vertical (b n)),
    fun n => ⟨b n,hb n,rfl⟩,cube_bounded_limit hc (fun n => inThree_cont hc (hb n).cont)
      (slice_mem he (inThree_cont hc hw.cont)) (C := 1)
      (fun n => ae_of_all _ (hb n).bound) (ae_of_all _ fun z => ?_)⟩
  by_cases hz : z.im ∈ E
  · rw [slice,indicator_of_mem (show z ∈ im ⁻¹' E from hz)]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      simp [vertical,b,(hv n _).mp hz,sub_add_cancel]
  · rw [slice,indicator_of_notMem (show z ∉ im ⁻¹' E from hz)]
    have hh := (continuous_ofReal.tendsto _).comp (hε0.const_mul (w z.im))
    rw [mul_zero,ofReal_zero] at hh
    apply hh.congr'
    filter_upwards [hε0.eventually (eventually_notMem_thickening_of_infEDist_pos
      (show z.im ∉ closure E by rwa [he.closure_eq]))] with n hn
    rw [← hs n,Function.notMem_support] at hn
    simp [vertical,b,hn]

theorem slice_approx (hc : IsCompact T) {E : ℕ → Set ℝ} (he : ∀ n, IsCompact (E n))
    (h : ∀ᵐ z ∂volume.restrict T, ∀ᶠ n in atTop, z ∈ layers T (E n)) (hf : Continuous f) :
    Tendsto (fun n => cube T (slice (E n) f)) atTop (𝓝 (cube T f)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine cube_bounded_limit hc (fun n => slice_mem (he n).isClosed (inThree_cont hc hf))
    (inThree_cont hc hf) (C := C) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact (norm_indicator_le_norm_self f x).trans (hC x hx)
  · filter_upwards [h] with z hz
    apply tendsto_const_nhds.congr'
    exact hz.mono (fun n hn => (indicator_of_mem hn.2 f).symm)


def actThree (hc : IsCompact T) (u : Three T) (P : Polynomial ℂ) :=
  multThree hc (ev_entire P).continuous u

theorem slice_point (hc : IsCompact T) (he : IsCompact E) (hi : E ⊆ rheightᶜ)
    (hw : Trial w) (hf : Continuous f) :
    cube T (slice E f) ∈ closure (range (actThree hc (cube T (slice E (vertical w))))) := by
  let S := layers T E
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp (layers_compact hc he.isClosed)
  have hn (z : ℂ) : vertical w z ≠ 0 := ofReal_ne_zero.mpr (hw.pos _).ne'
  let F : C(S,ℂ) := ⟨_,(hf.div hw.cont hn).comp continuous_subtype_val⟩
  have hl := height_lavrentiev (S := S) (fun z hz => hi hz.2) F
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun n => approx_of_polyAlg hl (ε n) (by unfold ε; positivity)
  let G := fun n => slice E (vertical w) * ev (P n)
  have hv := slice_mem he.isClosed (inThree_cont hc hw.cont)
  have hm (n : ℕ) : InThree T (G n) := inThree_mul hc hv (ev_entire _).continuous
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ T) : ‖G n z - slice E f z‖ ≤ ε n := by
    by_cases hz' : z ∈ im ⁻¹' E
    · have h1 := hP n ⟨z,hz,hz'⟩
      change ‖ev (P n) z - f z / vertical w z‖ < ε n at h1
      simp only [G,slice,Pi.mul_apply,indicator_of_mem hz']
      rw [show vertical w z * ev (P n) z - f z =
        vertical w z * (ev (P n) z - f z / vertical w z) by
          rw [mul_sub,mul_div_cancel₀ _ (hn z)],norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw.bound z)).trans h1.le
    · simp only [G,slice,Pi.mul_apply,indicator_of_notMem hz',zero_mul,sub_zero,norm_zero]
      unfold ε
      positivity
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => cube T (G n),fun n =>
    ⟨P n,multThree_cube hc (ev_entire _).continuous hv⟩,
    cube_bounded_limit hc hm (slice_mem he.isClosed (inThree_cont hc hf)) (C := 1+C) ?_ ?_⟩
  · intro n
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    have h1 : ε n ≤ 1 := div_le_self (by norm_num) (by simp)
    have h2 : ‖slice E f z‖ ≤ C := (norm_indicator_le_norm_self _ _).trans (hC z hz)
    linarith [hd n z hz,norm_le_norm_sub_add (G n z) (slice E f z)]
  · filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hd n z hz) hε0

abbrev TrialSpace (T : Set ℂ) := ↥(closure (trials T))

def reaches (hc : IsCompact T) (U : Set (Three T)) : Set (TrialSpace T) :=
  {u | ∃ P, actThree hc u.1 P ∈ U}

theorem reaches_open (hc : IsCompact T) {U : Set (Three T)} (ho : IsOpen U) :
    IsOpen (reaches hc U) := by
  unfold reaches
  rw [ofPred_exists]
  exact isOpen_iUnion fun P =>
    ho.preimage ((multThree hc (ev_entire P).continuous).continuous.comp continuous_subtype_val)

theorem reaches_dense (hc : IsCompact T) {U : Set (Three T)} (ho : IsOpen U)
    (hf : Continuous f) (hu : cube T f ∈ U) : Dense (reaches hc U) := by
  intro u
  rw [closure_subtype]
  apply closure_minimal _ isClosed_closure u.property
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨E,hE,hi,h⟩ := exists_layers hc
  have ht := slice_approx hc hE h hw.cont
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [(slice_approx hc hE h hf).eventually (ho.mem_nhds hu)] with n hn
  obtain ⟨_,hv,P,hP⟩ := mem_closure_iff.mp
    (slice_point hc (hE n) (hi n) hw hf) U ho hn
  apply subset_closure
  exact ⟨⟨_,slice_trial hc (hE n).isClosed hw⟩,⟨P,hP.symm ▸ hv⟩,rfl⟩


/-- Only the integrability exponent three is needed in the construction. -/
structure VerticalWeight (hc : IsCompact T) (u : Three T) : Prop where
  approx : ∃ v : ℕ → ℝ → ℝ, (∀ n, Trial (v n)) ∧
    Tendsto (fun n => cube T (vertical (v n))) atTop (𝓝 u)
  dense : ∀ f : ℂ → ℂ, Continuous f → cube T f ∈ closure (range (actThree hc u))

open TopologicalSpace in
theorem weight_exists (hc : IsCompact T) : ∃ u, VerticalWeight hc u := by
  let : Fact ((3:ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  let : CompleteSpace (TrialSpace T) :=
    @IsClosed.completeSpace_coe _ _ _ _ isClosed_closure
  have ht : Trial (fun _ => 1) := ⟨contDiff_const,fun _ => one_pos,fun _ => le_rfl⟩
  let : Nonempty (TrialSpace T) :=
    ⟨⟨_,subset_closure (show _ ∈ trials T from ⟨_,ht,rfl⟩)⟩⟩
  let A := {U ∈ countableBasis (Three T) | ∃ f : ℂ → ℂ, Continuous f ∧ cube T f ∈ U}
  have : Countable A := (countable_countableBasis _).mono (sep_subset _ _)
  have hd : Dense (⋂ U : A, reaches hc U.val) := by
    apply dense_iInter_of_isOpen (fun U => reaches_open _ (isOpen_of_mem_countableBasis U.property.1))
    intro U
    obtain ⟨f,hf,hu⟩ := U.property.2
    exact reaches_dense hc (isOpen_of_mem_countableBasis U.property.1) hf hu
  obtain ⟨u,hu⟩ := hd.nonempty
  refine ⟨u.val,?_,?_⟩
  · obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp u.property
    choose v hv he using hx
    exact ⟨v,hv,by simp_rw [← he]; exact h⟩
  · intro f hf
    apply _root_.mem_closure_iff.mpr
    intro U ho hU
    obtain ⟨V,hV,hh,hvu⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp (ho.mem_nhds hU)
    obtain ⟨P,hP⟩ := mem_iInter.mp hu ⟨V,hV,f,hf,hh⟩
    exact ⟨_,hvu hP,P,rfl⟩

end Ensemble

