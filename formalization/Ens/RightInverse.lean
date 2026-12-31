module

public import Ens.FullRank

/-! Right inverses for continuous families with finite-dimensional range. -/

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

theorem unit_inverse_cont {A : Type*} [NormedRing A] [CompleteSpace A] {P : T → A}
    {S : Set T} (hp : Continuous P) (hu : ∀ t ∈ S, IsUnit (P t)) :
    ContinuousOn (fun t => Ring.inverse (P t)) S := by
  intro t ht
  have h : ContinuousAt Ring.inverse (P t) := by
    obtain ⟨u,e⟩ := hu t ht
    rw [← e]
    exact NormedRing.inverse_continuousAt u
  exact (h.comp hp.continuousAt).continuousWithinAt

theorem right_operators [ParacompactSpace T] [FiniteDimensional K F]
    {A : T → E →L[K] F} (ha : Continuous A) (hs : ∀ t, Function.Surjective (A t)) :
    ∃ R : T → F →L[K] E, Continuous R ∧ ∀ t y, A t (R t y) = y := by
  let := FiniteDimensional.completeSpace K F
  let := NormedSpace.restrictScalars ℝ K E
  let := NormedSpace.restrictScalars ℝ K F
  let W (t : T) := {B : F →L[K] E | ∀ y, A t (B y) = y}
  have hv (t) : Convex ℝ (W t) := by
    intro B hB C hC a b _ _ he y
    change A t (a • B y + b • C y) = y
    rw [map_add,← IsScalarTower.algebraMap_smul K a,← IsScalarTower.algebraMap_smul K b,
      map_smul,map_smul,hB y,hC y,← add_smul,← map_add,he,map_one,one_smul]
  obtain ⟨G,hG⟩ := exists_continuous_forall_mem_convex_of_local hv (fun t => by
    obtain ⟨B,hB⟩ := (A t).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (hs t))
    let P x := (A x).comp B
    have hp : Continuous P := ha.clm_comp continuous_const
    let U := {x | IsUnit (P x)}
    have hu : U ∈ 𝓝 t := (Units.isOpen.preimage hp).mem_nhds
      (show IsUnit ((A t).comp B) by rw [hB]; exact isUnit_one)
    refine ⟨U,hu,fun x => B.comp (Ring.inverse (P x)),
      continuousOn_const.clm_comp (unit_inverse_cont hp (fun _ h => h)),fun x hx y => ?_⟩
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel (P x) hx) y)
  exact ⟨G,G.continuous,hG⟩

def opM (A : Rect K k m) : ListVec K m →L[K] ListVec K k :=
  (mult A).toContinuousLinearMap

theorem opM_apply (A : Rect K k m) (x) : opM A x = mult A x := rfl

theorem opM_cont : Continuous (opM (K := K) (m := m) (k := k)) := by
  apply continuous_clm_apply.mpr
  intro x
  apply continuous_pi
  intro i
  simp only [opM_apply,mult_apply]
  fun_prop

end Selection
end Ensemble

