module

public import Ens.Pairs
public import Ens.LeftDiagonal
public import Ens.Constant
public import Ens.StateLower

/-! Use the model for both sufficiency statements, after the dimension test. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

variable {ι : K →+* ℂ} {isReal : Prop} {T : Set (Vec ℝ k)}

theorem state_free (ht : Transfer ι) (hc : IsCompact T) (hn : 0 < n) (ha : α ∈ Icc (0:ℝ) 1)
    (make : ∀ {S : Set (Vec ℝ 2)}, IsCompact S → (isReal → Even n) → Nonempty (Template ι S n))
    (h : stateThreshold k n m s isReal) :
    ∃ (A : C(T,Mat K n n)) (B : C(T,Mat K n m)),
      (Regular T s α A ∧ Regular T s α B ∧ Controllable A B) ∧ SpecialPair ι A B := by
  obtain ⟨rfl,hw,he⟩ := h
  let _ := isCompact_iff_compactSpace.mp hc
  obtain ⟨D⟩ := make hc he
  exact D.free ht hn ha hw

theorem state_const (ht : Transfer ι) (hc : IsCompact T) (ha : α ∈ Icc (0:ℝ) 1)
    (make : ∀ {S : Set (Vec ℝ 2)}, IsCompact S → (isReal → Even n) → Nonempty (Template ι S n))
    (B₀ : Mat K n m) (h : stateThreshold k n B₀.rank s isReal) :
    ∃ A : C(T,Mat K n n), Regular T s α A ∧ Controllable A (ContinuousMap.const T B₀) := by
  obtain ⟨rfl,hw,he⟩ := h
  let _ := isCompact_iff_compactSpace.mp hc
  obtain ⟨D⟩ := make hc he
  exact D.constant ht ha B₀ hw

end Ensemble

