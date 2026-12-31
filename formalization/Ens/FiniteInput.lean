module

public import Ens.Layers
public import Ens.Interval

/-! Both finiteness equivalences and the two width estimates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

variable {Γ Λ : Set (X × ℂ)} {ρ : Prop} {x : X} {M : ℝ}

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

variable {u v : Col L m} {c : Jet L} {i : Fin m}

variable {F Z Y : Set ℂ} {U : ℂ → Col L m} {B₀ B₁ B₂ : Tuple X n m}

theorem bounded_control (hD : ∀ x, D x = (A x).map ι) (hn : 0 < n) (hd : RealDrift ρ D)
    (hs : maxMultiplicity ι A ≤ m) (hp : BoundedProjections ι A) :
    ∃ B : Tuple X n (m+1), Fixed ρ _ B ∧ Controllable D (ofColumns B) := by
  have hm := hs.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ m))
  have h := full_setting hD hd (Nat.succ_pos m) hn (fun _ => enough_n _) hp hm
  obtain ⟨B,hB,_,hg⟩ := strict_close (B₀ := 0) h
    (fun z => Nat.lt_succ_of_le ((size_graph hD hs).bound z)) (fun _ => star_zero _) zero_lt_one
  exact ⟨B,hB,hg.control h⟩

theorem finite_bounds (hD : ∀ x, D x = (A x).map ι) (hn : 0 < n) (hd : RealDrift ρ D)
    (hl : maxMultiplicity ι A ≤ minInputs A)
    (convertB : ∀ {l}, ∀ B : Tuple X n l, Fixed ρ _ B → Controllable D (ofColumns B) →
      ∃ U : C(X,Mat K n l), Controllable A U) :
    let d := maxMultiplicity ι A
    let N := ⨆ z ∈ spectralSet ι A, (fiber ι A z).encard
    (minInputs A < ⊤ ↔ N < ⊤) ∧ (N < ⊤ ↔ d < ⊤) ∧
      (d < ⊤ →
        d ≤ minInputs A ∧ minInputs A ≤ (1 + (Nat.log 2 (maxRootOrder ι A) : ℕ∞)) * (d + 1) ∧
        (BoundedProjections ι A → minInputs A = d ∨ minInputs A = d + 1)) := by
  intro d N
  let a := 1+Nat.log 2 (maxRootOrder ι A)
  have ha (m : ℕ) (hm : (m:ℕ∞) = d) : minInputs A ≤ (↑(a*(m+1)) : ℕ∞) := by
    obtain ⟨B,hB,hc⟩ := log_control hD hn hd hm.ge
    obtain ⟨U,hU⟩ := convertB B hB hc
    exact minInputs_le A (by unfold a; positivity) hU
  have hf := fiberBound_iff ι A
  refine ⟨⟨fun h => hf.mpr (hl.trans_lt h),fun h => ?_⟩,hf,fun h => ⟨hl,?_,fun hp => ?_⟩⟩
  · obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (hf.mp h).ne
    exact (ha m hm).trans_lt (ENat.natCast_lt_top _)
  · obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp h.ne
    simpa only [a,ENat.natCast_mul,ENat.natCast_add,ENat.natCast_one,hm] using ha m hm
  · obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp h.ne
    obtain ⟨B,hB,hc⟩ := bounded_control hD hn hd hm.ge hp
    obtain ⟨U,hU⟩ := convertB B hB hc
    have hh := minInputs_le A (Nat.succ_pos _) hU
    rw [Nat.succ_eq_add_one,ENat.natCast_add,ENat.natCast_one,hm] at hh
    exact (eq_or_lt_of_le hl).imp Eq.symm (fun h' =>
      le_antisymm hh ((ENat.add_one_le_iff h.ne).mpr h'))

end Primary
end Ensemble

