module

public import Ens.Flow
public import Ens.Step
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Closed reachable spaces at a prescribed positive time (the first part of Proposition 2.1). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Filter Topology

section ClosedSubspaces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Submodule ℝ E} {g : ℝ → E} {a b : ℝ}

theorem intervalIntegral_mem_submodule [CompleteSpace E] (hS : IsClosed (S : Set E))
    (hg : ∀ t, g t ∈ S) (hi : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t) ∈ S := by
  have hz : ∀ t, S.mkQL (g t) = 0 := fun t => (Submodule.Quotient.mk_eq_zero S).2 (hg t)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL _ = 0
  rw [← S.mkQL.intervalIntegral_comp_comm hi]
  simp [hz]

theorem deriv_mem_submodule (hS : IsClosed (S : Set E)) {w : E}
    (hd : HasDerivAt g w a) (hg : ∀ᶠ t in 𝓝 a, g t ∈ S) :
    w ∈ S := by
  apply hS.mem_of_tendsto hd.tendsto_slope
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module]
  exact S.smul_mem _ (S.sub_mem ht hg.self_of_nhds)

end ClosedSubspaces

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X] (A : C(X, Mat K n n)) (B : C(X, Mat K n m)) {T : ℝ}

/-- The integral before evaluation, valued in the whole space of continuous profiles. -/
def response (T : ℝ) (u : ℝ → Vec K m) : C(X, Vec K n) :=
  ∫ t in (0:ℝ)..T, flow A (input B (u t)) (T-t)

theorem trajectory_integrable {u : ℝ → Vec K m} (hu : Step T u) :
    IntervalIntegrable (fun t => flow A (input B (u t)) (T-t)) volume 0 T :=
  hu.integrable (f := fun t c => flow A (input B c) (T-t)) fun c =>
    (continuous_flow A (input B c)).comp (continuous_const.sub continuous_id)

theorem response_apply {u : ℝ → Vec K m} (hu : Step T u) (x : X) :
    response A B T u x = endpoint A B T u x := by
  rw [response, ← ContinuousMap.evalCLM_apply ℝ,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (trajectory_integrable A B hu)]
  simp only [ContinuousMap.evalCLM_apply, flow_apply, input_apply, endpoint]

/-- The space reachable at the particular time T. -/
def reached (hT : 0 < T) : Submodule K C(X, Vec K n) where
  carrier := {f | ∃ u, Step T u ∧ response A B T u = f}
  zero_mem' := ⟨_, Step.const hT 0, by simp [response, flow]⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, hu.add hv, ?_⟩
    unfold response
    rw [← intervalIntegral.integral_add (trajectory_integrable A B hu) (trajectory_integrable A B hv)]
    simp only [flow, Pi.add_apply, map_add]
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨_, hu.map (c • ·), ?_⟩
    simp only [response, flow, Function.comp_apply, map_smul, intervalIntegral.integral_smul]

/-- The algebraic polynomial module, described by its spanning family. -/
def krylov : Submodule K C(X, Vec K n) :=
  Submodule.span K {f | ∃ k v, f = orbit A B k v}

theorem orbit_mem (k : ℕ) (v : Vec K m) : orbit A B k v ∈ krylov A B :=
  Submodule.subset_span ⟨k, v, rfl⟩

theorem krylov_le_iff {S : Submodule K C(X, Vec K n)} :
    krylov A B ≤ S ↔ ∀ k v, orbit A B k v ∈ S := by
  refine ⟨fun h k v => h (orbit_mem A B k v), fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨k,v,rfl⟩
  exact h k v

theorem reached_le (hT : 0 < T) : reached A B hT ≤ (krylov A B).topologicalClosure := by
  rintro _ ⟨u, hu, rfl⟩
  have hS := (krylov A B).isClosed_topologicalClosure
  apply intervalIntegral_mem_submodule
    (S := (krylov A B).topologicalClosure.restrictScalars ℝ) hS _ (trajectory_integrable A B hu)
  intro t
  exact flow_mem A _ hS (fun k => (krylov A B).le_topologicalClosure (orbit_mem A B k (u t))) _


theorem pulse_mem (hT : 0 < T) (v : Vec K m) {b : ℝ} (hb : b ∈ Icc (0:ℝ) T) :
    (∫ t in (0:ℝ)..b, flow A (input B v) (T-t)) ∈ reached A B hT := by
  refine ⟨_, Step.pulse hT b v, ?_⟩
  rw [response, ← intervalIntegral.integral_indicator (μ := volume) hb]
  congr 1
  funext t
  by_cases ht : t ≤ b
  · simp [Set.indicator, ht]
  · simp [Set.indicator, ht, flow]

theorem flow_orbit_mem (hT : 0 < T) (v : Vec K m) (k : ℕ) :
    ∀ b ∈ Ioo (0:ℝ) T, flow A (orbit A B k v) (T-b) ∈ (reached A B hT).topologicalClosure := by
  let S := (reached A B hT).topologicalClosure.restrictScalars ℝ
  have hS : IsClosed (S : Set C(X, Vec K n)) := (reached A B hT).isClosed_topologicalClosure
  induction k with
  | zero =>
    intro b hb
    rw [orbit, pow_zero, act_one]
    have hc : Continuous (fun t => flow A (input B v) (T-t)) :=
      (continuous_flow A (input B v)).comp (continuous_const.sub continuous_id)
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 b)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    apply deriv_mem_submodule hS hd
    filter_upwards [isOpen_Ioo.mem_nhds hb] with t ht
    exact (reached A B hT).le_topologicalClosure (pulse_mem A B hT v (Ioo_subset_Icc_self ht))
  | succ k ih =>
    intro b hb
    rw [orbit_succ]
    have hd := (flow_hasDerivAt A (orbit A B k v) (T-b)).scomp b ((hasDerivAt_id' b).const_sub T)
    rw [neg_smul, one_smul] at hd
    apply S.neg_mem_iff.mp
    apply deriv_mem_submodule hS hd
    filter_upwards [isOpen_Ioo.mem_nhds hb] with t ht
    exact ih t ht

theorem krylov_le (hT : 0 < T) : krylov A B ≤ (reached A B hT).topologicalClosure := by
  rw [krylov_le_iff]
  intro k v
  have hc : Continuous (fun b => flow A (orbit A B k v) (T-b)) :=
    (continuous_flow A _).comp (continuous_const.sub continuous_id)
  have hmem : T ∈ closure (Ioo (0:ℝ) T) := by
    rw [closure_Ioo hT.ne]
    exact right_mem_Icc.mpr hT.le
  have hin := closure_minimal (fun b hb => flow_orbit_mem A B hT v k b hb)
    ((reached A B hT).isClosed_topologicalClosure.preimage hc) hmem
  change flow A _ (T-T) ∈ (reached A B hT).topologicalClosure at hin
  rwa [sub_self, flow_zero] at hin

theorem closure_reached (hT : 0 < T) :
    (reached A B hT).topologicalClosure = (krylov A B).topologicalClosure :=
  le_antisymm ((reached A B hT).topologicalClosure_minimal
    (reached_le A B hT) (krylov A B).isClosed_topologicalClosure)
    ((krylov A B).topologicalClosure_minimal
      (krylov_le A B hT) (reached A B hT).isClosed_topologicalClosure)

end Ensemble

