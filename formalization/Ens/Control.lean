module

public import Ens.Reach
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The uniform control criterion and the Gδ clause of Theorem A. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X] (A : C(X, Mat K n n)) (B : C(X, Mat K n m))

theorem response_error_iff {T : ℝ} {u : ℝ → Vec K m} (hu : Step T u) (f : C(X, Vec K n))
    {ε : ℝ} (hε : 0 < ε) :
    (⨆ x : X, ‖endpoint A B T u x - f x‖ₑ) < ENNReal.ofReal ε ↔
    dist f (response A B T u) < ε := by
  rw [dist_comm, dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm,
    ContinuousMap.eNorm_eq_iSup_eNorm]
  simp only [ContinuousMap.sub_apply, response_apply A B hu]

theorem reachable_iff {T : ℝ} (hT : 0 < T) :
    (∀ f : C(X, Vec K n), ∀ ε : ℝ, 0 < ε → ∃ u : ℝ → Vec K m,
      Step T u ∧ (⨆ x : X, ‖endpoint A B T u x - f x‖ₑ) < ENNReal.ofReal ε) ↔
    (krylov A B).topologicalClosure = ⊤ := by
  rw [← closure_reached A B hT, ← Submodule.dense_iff_topologicalClosure_eq_top]
  constructor
  · intro h f
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u,hu,hh⟩ := h f ε hε
    exact ⟨_, ⟨u,hu,rfl⟩,(response_error_iff A B hu f hε).mp hh⟩
  · intro h f ε hε
    obtain ⟨_, ⟨u,hu,rfl⟩,hh⟩ := Metric.mem_closure_iff.mp (h f) ε hε
    exact ⟨u,hu,(response_error_iff A B hu f hε).mpr hh⟩

theorem controllable_iff :
    Controllable A B ↔ (krylov A B).topologicalClosure = ⊤ :=
  ⟨fun h => (reachable_iff A B one_pos).mp (h 1 one_pos),
    fun h _ hT => (reachable_iff A B hT).mpr h⟩

theorem controllable_iff_dense :
    Controllable A B ↔ Dense (krylov A B : Set C(X, Vec K n)) :=
  (controllable_iff A B).trans Submodule.dense_iff_topologicalClosure_eq_top.symm

theorem controllable_mono {l : ℕ} {D : C(X, Mat K n l)}
    (h : Controllable A B) (hle : krylov A B ≤ krylov A D) : Controllable A D :=
  (controllable_iff_dense A D).mpr (((controllable_iff_dense A B).mp h).mono hle)

theorem extend_krylov_section {f : C(X, Vec K n)} (hf : f ∈ krylov A B) :
    ∃ F : C(C(X, Mat K n m), C(X, Vec K n)), F B = f ∧ ∀ D, F D ∈ krylov A D := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,v,rfl⟩ := h
    exact ⟨⟨_, continuous_orbit A k v⟩,rfl,fun D => orbit_mem A D k v⟩
  | zero => exact ⟨0,rfl,fun D => (krylov A D).zero_mem⟩
  | add f g _ _ hf hg =>
    obtain ⟨F,rfl,hF⟩ := hf
    obtain ⟨G,rfl,hG⟩ := hg
    exact ⟨F + G, rfl, fun D => (krylov A D).add_mem (hF D) (hG D)⟩
  | smul c f _ hf =>
    obtain ⟨F,rfl,hF⟩ := hf
    exact ⟨c • F, rfl, fun D => (krylov A D).smul_mem c (hF D)⟩

theorem isOpen_meets_krylov {U : Set C(X, Vec K n)} (hU : IsOpen U) :
    IsOpen {B : C(X, Mat K n m) | (U ∩ krylov A B).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  rintro B ⟨f,hf,hk⟩
  obtain ⟨F,rfl,hF⟩ := extend_krylov_section A B hk
  filter_upwards [(hU.preimage F.continuous).mem_nhds hf] with D hD
  exact ⟨_,hD,hF D⟩

open TopologicalSpace in
theorem isGδ_controllable :
    IsGδ {B : C(X, Mat K n m) | Controllable A B} := by
  let b := countableBasis C(X, Vec K n)
  have hb := isBasis_countableBasis C(X, Vec K n)
  have he : {B : C(X, Mat K n m) | Controllable A B} =
      ⋂ U ∈ b, {B : C(X, Mat K n m) | (U ∩ krylov A B).Nonempty} := by
    ext B
    simp only [mem_ofPred_eq, controllable_iff_dense, hb.dense_iff, mem_iInter]
    exact ⟨fun h U hU => h U hU (nonempty_of_mem_countableBasis hU),
      fun h U hU _ => h U hU⟩
  rw [he]
  exact IsGδ.biInter_of_isOpen (countable_countableBasis _) fun U hU =>
    isOpen_meets_krylov A (isOpen_of_mem_countableBasis hU)

end Ensemble

