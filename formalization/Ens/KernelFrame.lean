module

public import Ens.Retract

/-! Extending directions in a moving kernel, relative to the anchored sides. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

variable {T : Type*} [MetricSpace T] {K : Type} [RCLike K]
  {k m n d j : ℕ} {ε δ : ℝ}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]

variable [CompactSpace T] [ContractibleSpace T] {S H : Set T}
  [FiniteDimensional K E] [FiniteDimensional K F]

theorem Side.kernel (h : Side S H) (ht : Fits T d) (hd : d ≤ finrank ℝ K)
    (hE : finrank K F < finrank K E)
    {A : T → E →L[K] F} (hc : Continuous A) (hs : ∀ t, Function.Surjective (A t))
    (f : C(T,E)) (hf : ∀ t ∈ S, f t ≠ 0 ∧ A t (f t) = 0) :
    ∃ (g : C(T,E)) (c : T → K), ContinuousOn c S ∧ (∀ t ∈ H, c t = 1) ∧
      (∀ t ∈ S, c t ≠ 0 ∧ g t = c t • f t) ∧ ∀ t, g t ≠ 0 ∧ A t (g t) = 0 := by
  obtain ⟨s,hA⟩ := contract_related hc hs
  obtain ⟨U,V,hu,hv,he,he',h₁,h₂⟩ := hA.both
  let W := LinearMap.ker (A s).toLinearMap
  have hw : 0 < finrank K W := by
    have hh := (A s).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hs s),finrank_top] at hh
    exact Nat.pos_of_ne_zero fun h => by
      change finrank K W = 0 at h
      change _ + finrank K W = _ at hh
      omega
  let w : C(S,W) := ⟨fun t => ⟨V t (f t),show A s _ = 0 from
      (he' t (f t)).trans (hf _ t.property).2⟩,
    ((hv.comp continuous_subtype_val).clm_apply (f.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let := NormedSpace.restrictScalars ℝ K W
  let := FiniteDimensional.completeSpace K W
  obtain ⟨v,_,hv'⟩ := extend_closed (IsClosedEmbedding.subtypeVal h.closed) w
    univ_nonempty isClosed_univ convex_univ (fun _ => mem_univ _)
  have eq t (ht : t ∈ S) : U t (v t) = f t := by
    rw [show v t = w ⟨t,ht⟩ from hv' ⟨t,ht⟩]
    exact h₂ t (f t)
  have hne t (ht : t ∈ S) : v t ≠ 0 := by
    intro e
    apply (hf _ ht).1
    rw [← eq t ht,e,Submodule.coe_zero,map_zero]
  obtain ⟨g,c,hc,hc',hg,hg'⟩ := h.extend ht hd hw v hne
  refine ⟨⟨fun t => U t (g t),hu.clm_apply (continuous_subtype_val.comp g.continuous)⟩,c,hc,hc',
    fun t ht => ⟨(hg _ ht).1,?_⟩,fun t => ⟨?_,(he t (g t)).trans (g t).property⟩⟩
  · change U t (g t) = _
    rw [(hg _ ht).2,Submodule.coe_smul_of_tower,map_smul,eq _ ht]
  · intro h0
    change U t (g t) = 0 at h0
    have hm := h₁ t (g t)
    rw [h0,map_zero] at hm
    exact hg' t (Subtype.ext hm.symm)

theorem Side.matrix (h : Side S H) (ht : Fits T d) (hd : d ≤ finrank ℝ K)
    (hk : k < m) {A : T → Rect K k m} (hc : Continuous A)
    (hs : ∀ t, A t ∈ full K k m)
    (f : C(T,ListVec K m)) (hf : ∀ t ∈ S, f t ≠ 0 ∧ mult (A t) (f t) = 0) :
    ∃ (g : C(T,ListVec K m)) (c : T → K), ContinuousOn c S ∧ (∀ t ∈ H, c t = 1) ∧
      (∀ t ∈ S, c t ≠ 0 ∧ g t = c t • f t) ∧
      ∀ t, g t ≠ 0 ∧ mult (A t) (g t) = 0 :=
  h.kernel ht hd (by simpa [ListVec] using hk) (opM_cont.comp hc)
    (fun t => full_iff.mp (hs t)) f hf

end Selection
end Ensemble

