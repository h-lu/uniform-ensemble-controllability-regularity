module

public import Ens.RightInverse

/-! Transporting kernels along a contraction by small invertible changes. -/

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

variable [CompactSpace T] [FiniteDimensional K E] [FiniteDimensional K F]

def Related (A B : T → E →L[K] F) :=
  ∃ U : T → E →L[K] E, Continuous U ∧ (∀ t, IsUnit (U t)) ∧
    ∀ t x, B t (U t x) = A t x

variable {A B D : T → E →L[K] F}

omit [CompactSpace T] [FiniteDimensional K E] [FiniteDimensional K F] in
theorem Related.trans (h : Related A B) (g : Related B D) : Related A D := by
  obtain ⟨U,hu,hu',hu''⟩ := h
  obtain ⟨V,hv,hv',hv''⟩ := g
  exact ⟨fun t => V t * U t,hv.mul hu,fun t => (hv' t).mul (hu' t),
    fun t x => (hv'' t (U t x)).trans (hu'' t x)⟩

omit [CompactSpace T] [FiniteDimensional K F] in
theorem Related.both (h : Related A B) :
    ∃ U V : T → E →L[K] E, Continuous U ∧ Continuous V ∧
      (∀ t x, B t (U t x) = A t x) ∧ (∀ t x, A t (V t x) = B t x) ∧
      (∀ t x, V t (U t x) = x) ∧ ∀ t x, U t (V t x) = x := by
  obtain ⟨U,hu,hu',hu''⟩ := h
  let := FiniteDimensional.completeSpace K E
  let V t := Ring.inverse (U t)
  have hv : Continuous V := continuousOn_univ.mp (unit_inverse_cont hu (fun t _ => hu' t))
  have h₁ (t) (x) : V t (U t x) = x :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu' t)) x
  have h₂ (t) (x) : U t (V t x) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu' t)) x
  exact ⟨U,V,hu,hv,hu'',fun t x => by rw [← hu'' t (V t x),h₂],h₁,h₂⟩

omit [CompactSpace T] [FiniteDimensional K F] in
theorem Related.symm (h : Related A B) : Related B A := by
  obtain ⟨U,V,hu,hv,_,he,h₁,h₂⟩ := h.both
  exact ⟨V,hv,fun t => ⟨⟨V t,U t,ContinuousLinearMap.ext (h₁ t),ContinuousLinearMap.ext (h₂ t)⟩,
    rfl⟩,he⟩

theorem homotopy_related {P : I × T → E →L[K] F} (hc : Continuous P)
    (hp : ∀ x, Function.Surjective (P x)) (s u : I) :
    Related (fun t => P (s,t)) (fun t => P (u,t)) := by
  let := FiniteDimensional.completeSpace K E
  obtain ⟨R,hr,hs⟩ := right_operators hc hp
  refine isPreconnected_univ.induction₂ (fun x y =>
    Related (fun t => P (x,t)) (fun t => P (y,t))) ?_
    (fun _ _ _ _ _ _ h g => h.trans g) (fun _ _ _ _ h => h.symm)
    (mem_univ s) (mem_univ u)
  intro x _
  let W (p : I × T) : E →L[K] E := 1 + (R p).comp (P (x,p.2) - P p)
  have hw : Continuous W :=
    continuous_const.add (hr.clm_comp ((hc.comp (continuous_const.prodMk continuous_snd)).sub hc))
  have ho : IsOpen {y | ∀ t : T, IsUnit (W (y,t))} :=
    Primary.all_open (Units.isOpen.preimage hw)
  have hx : ∀ t : T, IsUnit (W (x,t)) := fun t => by simp [W]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
  refine ⟨fun t => W (y,t),hw.comp (continuous_const.prodMk continuous_id),hy,fun t a => ?_⟩
  change P (y,t) (a + R (y,t) (P (x,t) a - P (y,t) a)) = _
  rw [map_add,hs,add_sub_cancel]

theorem contract_related [ContractibleSpace T] (hc : Continuous A)
    (hs : ∀ t, Function.Surjective (A t)) :
    ∃ s : T, Related (fun _ => A s) A := by
  obtain ⟨s,h⟩ := id_nullhomotopic T
  obtain ⟨H⟩ := h.symm
  have h' := homotopy_related (hc.comp H.continuous) (fun p => hs _) 0 1
  exact ⟨s,by simpa using h'⟩

end Selection
end Ensemble

