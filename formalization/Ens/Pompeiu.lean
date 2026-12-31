module

public import Ens.AreaApprox
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Ens.Tietze
public import Mathlib.Geometry.Manifold.SmoothApprox

/-! Cauchy–Pompeiu on the plane and smooth cutoffs of functions given on an open neighborhood. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology OAI.CrouzeixHilbert
open scoped ComplexConjugate Real
variable {K : Set ℂ} [CompactSpace K] {a b c w z : ℂ} {δ : ℝ}

open SeveralComplexVariables
open scoped ContDiff
variable {f g : ℂ → ℂ} {U : Set ℂ}

theorem pompeiu_area (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (z : ℂ) :
    (∫ w : ℂ, db f w * (w-z)⁻¹) = -(π:ℂ) * f z := by
  let ψ := fun w : ℂ => f (w+z)
  have hψ : ContDiff ℝ 1 ψ := hf.comp (contDiff_id.add contDiff_const)
  have hcψ : HasCompactSupport ψ := hs.comp_isClosedEmbedding (isometry_add_right z).isClosedEmbedding
  have he : ∀ w, dbarAlong (fderiv ℝ ψ w) 1 = db f (w+z) := by
    intro w
    have hh := ((hf.differentiable one_ne_zero (w+z)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℝ) w).add_const z)).fderiv
    have h1 : fderiv ℝ ψ w = fderiv ℝ f (w+z) := by
      change fderiv ℝ (f ∘ (fun w => id w + z)) w = _
      rw [hh]
      ext v
      simp
    rw [h1,db]
  have hp := integral_inv_smul_dbarAlong_fderiv hψ hcψ
  simp only [he,smul_eq_mul,ψ,zero_add] at hp
  rw [← integral_add_right_eq_self _ z,neg_mul,← hp]
  simp only [add_sub_cancel_right,mul_comm]

theorem smooth_polyAlg (hne : K.Nonempty) (hk : IsConnected Kᶜ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (h0 : EqOn (db f) 0 (interior K)) (F : C(K,ℂ))
    (he : ∀ z : K, F z = f z) : F ∈ polyAlg K := by
  have h1 : Continuous (db f) := (show ContDiff ℝ 0 (db f) from
    contDiffOn_univ.mp (db_smooth isOpen_univ hf.contDiffOn (by simp))).continuous
  have h2 : HasCompactSupport (db f) :=
    hs.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_db
  have h3 := area_in_polyAlg hne hk h1 h2 h0 (-(π:ℂ) • F) fun z => by
    rw [pompeiu_area hf hs,ContinuousMap.smul_apply,smul_eq_mul,he]
  have hp : -(π:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Real.pi_ne_zero)
  simpa only [inv_smul_smul₀ hp] using (polyAlg K).smul_mem h3 (-(π:ℂ))⁻¹

omit [CompactSpace K] in
theorem cutoff_ambient (hc : IsCompact K) (ho : IsOpen U) (hK : K ⊆ U)
    {n : WithTop ℕ∞} (hn : n ≤ (∞ : WithTop ℕ∞)) (hf : ContDiffOn ℝ n f U) :
    ∃ g : ℂ → ℂ, ContDiff ℝ n g ∧ HasCompactSupport g ∧ EqOn g f K := by
  obtain ⟨V,hV,h1,h2,h3⟩ := exists_open_between_and_isCompact_closure hc ho hK
  obtain ⟨φ,hφ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hc.isClosed h1
  let g := fun z => (φ z : ℂ) * f z
  have ht : tsupport g ⊆ closure V := by
    refine tsupport_mul_subset_left.trans ((tsupport_comp_subset
      (g := Complex.ofReal) ofReal_zero φ).trans ?_)
    unfold tsupport
    rw [hs]
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun z => ?_,
    h3.of_isClosed_subset (isClosed_tsupport _) ht,fun z hz => ?_⟩
  · by_cases hz : z ∈ tsupport g
    · exact (ofRealCLM.contDiff.comp (hφ.of_le hn)).contDiffAt.mul
        (hf.contDiffAt (ho.mem_nhds (h2 (ht hz))))
    · exact (show ContDiffAt ℝ n (0 : ℂ → ℂ) z from contDiffAt_const).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hz)
  · simp [g,(he z).mp hz]


theorem smooth_restrict_polyAlg (hk : IsConnected Kᶜ)
    (ho : IsOpen U) (hK : K ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (h0 : DifferentiableOn ℂ f (interior K)) (F : C(K,ℂ))
    (he : ∀ z : K, F z = f z) : F ∈ polyAlg K := by
  rcases K.eq_empty_or_nonempty with he'|hne
  · have hh : F = 0 := ContinuousMap.ext fun z => (by simpa [he'] using z.property : False).elim
    rw [hh]
    exact (polyAlg K).zero_mem
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨g,hg,hs,hgf⟩ := cutoff_ambient hc ho hK (by simp) hf
  refine smooth_polyAlg hne hk hg hs ?_ F fun z => (he z).trans (hgf z.property).symm
  intro z hz
  rw [db_congr isOpen_interior (hgf.mono interior_subset) hz]
  exact db_holo (h0.differentiableAt (isOpen_interior.mem_nhds hz))

theorem runge_mem (hk : IsConnected Kᶜ) (ho : IsOpen U) (hK : K ⊆ U)
    (hf : DifferentiableOn ℂ f U) (F : C(K,ℂ)) (he : ∀ z : K, F z = f z) :
    F ∈ polyAlg K :=
  smooth_restrict_polyAlg hk ho hK (((hf.analyticOnNhd ho).contDiffOn ho.uniqueDiffOn).restrict_scalars ℝ)
    (hf.mono (interior_subset.trans hK)) F he

theorem lavrentiev (hk : IsConnected Kᶜ) (hi : interior K = ∅)
    (F : C(K,ℂ)) : F ∈ polyAlg K := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨f,hf⟩ := tietze_complex hc.isClosed.isClosedEmbedding_subtypeVal F
  apply (polynomialFunctions K).isClosed_topologicalClosure.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨g,hg,he,_⟩ := f.continuous.exists_contDiff_approx (n := 1)
    (ε := fun _ => ε/2) continuous_const (fun _ => half_pos hε)
  let G : C(K,ℂ) := ⟨_,hg.continuous.comp continuous_subtype_val⟩
  have hG : G ∈ polyAlg K := smooth_restrict_polyAlg hk isOpen_univ (subset_univ _)
    (f := g) (by simpa using hg.contDiffOn) (by rw [hi]; exact fun _ hz => hz.elim) G (fun _ => rfl)
  refine ⟨G,hG,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z => ?_)
    (half_lt_self hε)
  rw [ContinuousMap.sub_apply,← hf,← dist_eq_norm]
  exact (he z.val).le

theorem approx_of_polyAlg {F : C(K,ℂ)} (h : F ∈ polyAlg K) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z : K, ‖P.eval z.val - F z‖ < ε := by
  obtain ⟨G,hG,hg⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (polynomialFunctions K : Set C(K,ℂ)) from h) ε hε
  rw [polynomialFunctions_coe] at hG
  obtain ⟨P,rfl⟩ := hG
  refine ⟨P,fun z => ?_⟩
  rw [dist_comm,dist_eq_norm] at hg
  exact ((P.toContinuousMapOn K-F).norm_coe_le_norm z).trans_lt hg

end Ensemble

