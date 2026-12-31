module

public import Ens.Extension
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Relative avoidance in families of low parameter dimension. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

variable {T : Type*} [MetricSpace T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {K : Set T}
  {ε δ : ℝ} {a b : E}

def Fits (T : Type*) [TopologicalSpace T] (d : ℕ) :=
  ∃ e : T → (Fin d → ℝ), Continuous e ∧ Function.Injective e

variable {d : ℕ}

theorem fits_subsingleton [Subsingleton T] : Fits T 0 :=
  ⟨fun _ => 0,continuous_const,fun _ _ _ => Subsingleton.elim _ _⟩

theorem fits_I : Fits I 1 :=
  ⟨fun t _ => t.val,continuous_pi fun _ => continuous_subtype_val,fun _ _ h =>
    Subtype.ext (congrFun h 0)⟩

theorem fits_box : Fits Box 2 :=
  ⟨fun p i => if i = 0 then p.1.val else p.2.val,continuous_pi fun i => by
    by_cases h : i = 0
    · simpa [h] using (continuous_fst (X := I) (Y := I)).subtype_val
    · simpa [h] using (continuous_snd (X := I) (Y := I)).subtype_val,
    fun _ _ h => Prod.ext (Subtype.ext (congrFun h 0)) (Subtype.ext (congrFun h 1))⟩

variable [FiniteDimensional ℝ E]

theorem smooth_approx [CompactSpace T] {e : T → (Fin d → ℝ)} (hc : Continuous e)
    (hi : Function.Injective e) (f : C(T,E)) (he : 0 < ε) :
    ∃ g : (Fin d → ℝ) → E, Differentiable ℝ g ∧ ∀ t, dist (g (e t)) (f t) < ε := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨u,_,hu⟩ := extend_closed (hc.isClosedEmbedding hi) f univ_nonempty isClosed_univ
    convex_univ (fun _ => mem_univ _)
  obtain ⟨g,hg,hg',_⟩ := u.continuous.exists_contDiff_approx 1
    (continuous_const (y := ε)) (fun _ => he)
  exact ⟨g,hg.differentiable (by simp),fun t => by rw [← hu t]; exact hg' _⟩

def ThinBy (d : ℕ) (A : Set E) :=
  ∃ b : E, ∃ W : Submodule ℝ E, d + finrank ℝ W < finrank ℝ E ∧ ∀ x ∈ A, x-b ∈ W

omit [FiniteDimensional ℝ E] in
theorem ThinBy.mono {k : ℕ} (h : ThinBy d A) (hk : k ≤ d) : ThinBy k A := by
  obtain ⟨b,W,hW,hsub⟩ := h
  exact ⟨b,W,by omega,hsub⟩

theorem ThinBy.canMove [CompactSpace T] (h : ThinBy d A) (ht : Fits T d) : CanMove T Aᶜ := by
  obtain ⟨b,W,hW,hsub⟩ := h
  obtain ⟨e,hc,hi⟩ := ht
  intro f ε he
  obtain ⟨g,hg,hg'⟩ := smooth_approx hc hi f (half_pos he)
  let φ (p : (Fin d → ℝ) × W) := b + p.2.val - g p.1
  have hd : Differentiable ℝ φ :=
    ((differentiable_const b).add (W.subtypeL.differentiable.comp differentiable_snd)).sub
      (hg.comp differentiable_fst)
  have hd' := hd.dense_compl_range_of_finrank_lt_finrank (by simpa [finrank_prod] using hW)
  obtain ⟨c,hc',h₀⟩ := hd'.exists_dist_lt 0 (half_pos he)
  refine ⟨⟨fun t => g (e t) + c,(hg.continuous.comp hc).add continuous_const⟩,fun t =>
    ⟨fun ht => hc' ⟨(e t,⟨_,hsub _ ht⟩),?_⟩,?_⟩⟩
  · change b + (g (e t) + c - b) - g (e t) = c
    abel
  · refine (dist_triangle _ (g (e t)) _).trans_lt ?_
    rw [← add_halves ε]
    exact add_lt_add (by simpa [dist_eq_norm] using h₀) (hg' _)

theorem ThinBy.dense (h : ThinBy d A) : Dense Aᶜ := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨f,hf⟩ := (h.mono (Nat.zero_le d)).canMove (T := Unit) fits_subsingleton
    (ContinuousMap.const _ x) ε he
  exact ⟨f (), (hf ()).1,by rw [dist_comm]; exact (hf ()).2⟩

end Selection
end Ensemble

