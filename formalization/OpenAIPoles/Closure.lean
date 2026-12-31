-- Modified excerpt from openai/math, Apache-2.0, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Only the compact pole declarations and surrounding namespaces are included.
-- Replaced imports and added the Lean module header. See provenance.json.
module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.Analysis.Normed.Algebra.Spectrum
@[expose] public section
namespace OAI

/-! Polynomial Approximation. -/

noncomputable section

open scoped Topology

open Set Filter Metric MeasureTheory

namespace CrouzeixHilbert

def compactCauchyKernel (K : Set ℂ) (w : ↥(Kᶜ)) : C(K, ℂ) :=
  ⟨fun z => ((w : ℂ) - z)⁻¹, (continuous_const.sub continuous_subtype_val).inv₀
    (by
      intro z he
      apply w.property
      rw [show (w : ℂ) = (z : ℂ) from sub_eq_zero.mp he]
      exact z.property)⟩

theorem continuous_compactCauchyKernel (K : Set ℂ) : Continuous (compactCauchyKernel K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).inv₀
  intro wz he
  apply wz.1.property
  rw [show (wz.1 : ℂ) = (wz.2 : ℂ) from sub_eq_zero.mp he]
  exact wz.2.property

theorem compactCauchyKernel_mem_iff_resolvent {K : Set ℂ}
    (S : Subalgebra ℂ C(K, ℂ)) (x : S) (hx : ∀ z : K, (x : C(K, ℂ)) z = z)
    (w : ↥(Kᶜ)) : compactCauchyKernel K w ∈ S ↔ (w : ℂ) ∈ resolventSet ℂ x := by
  change _ ↔ IsUnit (algebraMap ℂ S (w : ℂ) - x)
  rw [isUnit_iff_exists_inv]
  constructor
  · intro hw
    refine ⟨⟨compactCauchyKernel K w, hw⟩, ?_⟩
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change ((w : ℂ) - (x : C(K, ℂ)) z) * ((w : ℂ) - z)⁻¹ = 1
    rw [hx]
    exact mul_inv_cancel₀ (fun he => w.property
      ((sub_eq_zero.mp he).symm ▸ z.property))
  · rintro ⟨y, hy⟩
    have he : compactCauchyKernel K w = (y : C(K, ℂ)) := by
      ext z
      have hp := congrArg (fun f : S => (f : C(K, ℂ)) z) hy
      change ((w : ℂ) - (x : C(K, ℂ)) z) * (y : C(K, ℂ)) z = 1 at hp
      rw [hx] at hp
      exact inv_eq_of_mul_eq_one_right hp
    rw [he]
    exact y.property

theorem coordinate_resolventSet_subset_compl {K : Set ℂ}
    (S : Subalgebra ℂ C(K, ℂ)) (x : S) (hx : ∀ z : K, (x : C(K, ℂ)) z = z) :
    resolventSet ℂ x ⊆ Kᶜ := by
  intro v hv hvin
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hv
  have he := congrArg (fun f : S => (f : C(K, ℂ)) ⟨v, hvin⟩) hy
  change (v - (x : C(K, ℂ)) ⟨v, hvin⟩) * (y : C(K, ℂ)) ⟨v, hvin⟩ = 1 at he
  rw [hx, sub_self, zero_mul] at he
  exact zero_ne_one he

theorem compactCauchyKernel_mem_polynomialClosure {K : Set ℂ} [CompactSpace K]
    (hne : K.Nonempty) (hc : IsConnected Kᶜ) (w : ↥(Kᶜ)) :
    compactCauchyKernel K w ∈ (polynomialFunctions K).topologicalClosure := by
  have : Nonempty K := hne.to_subtype
  let S := (polynomialFunctions K).topologicalClosure
  have : IsClosed (S : Set C(K, ℂ)) := (polynomialFunctions K).isClosed_topologicalClosure
  have : CompleteSpace S := IsClosed.completeSpace_coe
  have : NormOneClass S := ⟨by change ‖(1 : C(K, ℂ))‖ = 1; exact norm_one⟩
  let x : S := ⟨Polynomial.X.toContinuousMapOn K,
    (polynomialFunctions K).le_topologicalClosure (by
      rw [← SetLike.mem_coe, polynomialFunctions_coe]
      exact ⟨Polynomial.X, rfl⟩)⟩
  have hx (z : K) : (x : C(K, ℂ)) z = z := by simp [x]
  have hiff := compactCauchyKernel_mem_iff_resolvent S x hx
  have hsub := coordinate_resolventSet_subset_compl S x hx
  have hcl : IsClopen {w : ↥(Kᶜ) | compactCauchyKernel K w ∈ S} := by
    refine ⟨(show IsClosed (S : Set C(K, ℂ)) from inferInstance).preimage
      (continuous_compactCauchyKernel K), ?_⟩
    have he : {w : ↥(Kᶜ) | compactCauchyKernel K w ∈ S} =
        Subtype.val ⁻¹' resolventSet ℂ x := by ext w; exact hiff w
    rw [he]
    exact (spectrum.isOpen_resolventSet x).preimage continuous_subtype_val
  have hgood : {w : ↥(Kᶜ) | compactCauchyKernel K w ∈ S}.Nonempty := by
    let v : ℂ := (‖x‖ + 1 : ℝ)
    have hv : v ∈ resolventSet ℂ x := by
      apply spectrum.mem_resolventSet_of_norm_lt
      simp only [v, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < ‖x‖ + 1)]
      linarith
    exact ⟨⟨v, hsub hv⟩, (hiff _).mpr hv⟩
  have : PreconnectedSpace ↥(Kᶜ) := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have he := Set.mem_univ w
  rwa [← hcl.eq_univ hgood] at he

end CrouzeixHilbert

end

end OAI
