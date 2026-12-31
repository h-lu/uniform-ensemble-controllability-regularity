module

public import Ens.TestPartial
public import Ens.RowLower

/-! From classical representatives to the frozen Sobolev identities and uniqueness on smooth functions. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {Q U T : Set ℂ} {d m q s : ℕ} {p : ℝ≥0∞}
  {f : ℂ → Vec ℂ d} {J : Jets d q}

theorem compact_memLp {E : Type} [NormedAddCommGroup E] {g : ℂ → E}
    (hc : IsCompact Q) (hg : ContinuousOn g Q) (p : ℝ≥0∞) :
    MemLp g p (volume.restrict (interior Q)) := by
  have _ : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg
  refine MemLp.mono_measure (Measure.restrict_mono interior_subset le_rfl)
    (MemLp.of_bound (hg.aestronglyMeasurable hc.measurableSet) C ?_)
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx using hC x hx

theorem ClassicalData.continuous (h : ClassicalData Q q f J) : ContinuousOn f Q :=
  let h0 := h.2 0 (fun _ => false)
  h0.1.congr (h0.2.2 rfl).symm

theorem ClassicalData.toSobolev (h : ClassicalData Q q f J) (hc : IsCompact Q)
    (p : ℝ≥0∞) : SobolevData Q q p f J := by
  refine ⟨compact_memLp hc h.continuous p,fun j v =>
    ⟨compact_memLp hc (h.2 j v).1 p,fun hj => ?_,fun φ => ?_⟩⟩
  · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    exact (h.2 j v).2.2 hj (interior_subset hz)
  · refine Eq.trans (integral_congr_ae ?_) (weak_test_partial φ h.1 v (Nat.le_of_lt_succ j.isLt))
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    rw [(h.2 j v).2.1 hz]

def actualJets (q : ℕ) (f : ℂ → Vec ℂ d) : Jets d q := fun _ v => realPartial v f

theorem classical_of_contDiff (ho : IsOpen U) (hQ : Q ⊆ U) (hf : ContDiffOn ℝ q f U) :
    ClassicalData Q q f (actualJets q f) := by
  refine ⟨hf.mono (interior_subset.trans hQ),fun j v => ⟨?_,fun _ _ => rfl,?_⟩⟩
  · intro z hz
    exact (partial_continuous v (hf.contDiffAt (ho.mem_nhds (hQ hz)))
      (Nat.le_of_lt_succ j.isLt)).continuousWithinAt
  · rcases j with ⟨j,hj⟩
    intro h
    change j = 0 at h
    subst j
    exact fun _ _ => partial_zero _ _ _

theorem SobolevData.ae_partial (h : SobolevData Q q p f J) (hp : 1 ≤ p)
    (hf : ContDiffOn ℝ q f (interior Q)) (j : Fin (q+1)) (v : Directions j.val) :
    J j v =ᵐ[volume.restrict (interior Q)] realPartial v f := by
  let Ω : TopologicalSpace.Opens ℂ := ⟨interior Q,isOpen_interior⟩
  let μ := volume.restrict (interior Q)
  have hl : LocallyIntegrable (J j v) μ := (h.2 j v).1.locallyIntegrable hp
  have hv : ContinuousOn (realPartial v f) (interior Q) :=
    fun _ hx => (partial_continuous v (hf.contDiffAt (isOpen_interior.mem_nhds hx))
      (Nat.le_of_lt_succ j.isLt)).continuousWithinAt
  have he : ∀ᵐ x ∂μ, x ∈ interior Q → (J j v - realPartial v f) x = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hl.locallyIntegrableOn _).sub (hv.locallyIntegrableOn isOpen_interior.measurableSet))
    intro g hg hgc hgu
    let φ : TestFunction Ω ℝ ⊤ := ⟨g,hg,hgc,hgu⟩
    have hi : Integrable (fun x => g x • J j v x) μ :=
      hl.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
    have hi' : Integrable (fun x => g x • realPartial v f x) μ :=
      (test_mul_integrable φ hv).restrict
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub hi hi',sub_eq_zero]
    exact ((h.2 j v).2.2 φ).trans (weak_test_partial φ hf v (Nat.le_of_lt_succ j.isLt)).symm
  filter_upwards [he,ae_restrict_mem isOpen_interior.measurableSet] with x hx hx' using
    sub_eq_zero.mp (hx hx')

end Ensemble

