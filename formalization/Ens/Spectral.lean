module

public import Ens.Statement

/-! Spectral counts, including unbounded finite fibres and infinite fibres (1.2). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable (ι : K →+* ℂ) (A : C(X, Mat K n n))

theorem eigen_dim_pos {x : X} {z : ℂ} (hx : x ∈ fiber ι A z) :
    0 < Module.finrank ℂ ((operator ι A x).eigenspace z) :=
  Module.finrank_pos_iff.mpr <| Submodule.nontrivial_iff_ne_bot.mpr <|
    Module.End.hasEigenvalue_iff.mp hx

theorem fiber_encard_le (z : ℂ) : (fiber ι A z).encard ≤ multiplicity ι A z := by
  unfold multiplicity
  split
  next h =>
    rw [h.encard_eq_coe_toFinset_card]
    have p := Finset.card_nsmul_le_sum h.toFinset
      (fun x => (Module.finrank ℂ ((operator ι A x).eigenspace z) : ℕ∞)) 1
      (fun x hx => by
        exact_mod_cast eigen_dim_pos ι A (h.mem_toFinset.mp hx))
    simpa [nsmul_eq_mul] using p
  next => exact le_top

theorem multiplicity_le_of_finite {z : ℂ} (h : (fiber ι A z).Finite) :
    multiplicity ι A z ≤ (fiber ι A z).encard * n := by
  rw [multiplicity, dite_eq_left h, h.encard_eq_coe_toFinset_card]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul h.toFinset
    (fun x => (Module.finrank ℂ ((operator ι A x).eigenspace z) : ℕ∞)) n
    (fun x _ => ENat.natCast_le_natCast.mpr
      (((operator ι A x).eigenspace z).finrank_le.trans_eq finrank_euclideanSpace_fin))

theorem multiplicity_le_max {z : ℂ} (hz : z ∈ spectralSet ι A) :
    multiplicity ι A z ≤ maxMultiplicity ι A :=
  le_iSup₂_of_le z hz le_rfl

theorem finite_fiber {z : ℂ} (hz : z ∈ spectralSet ι A)
    (h : maxMultiplicity ι A < ⊤) : (fiber ι A z).Finite :=
  Set.encard_lt_top_iff.mp ((fiber_encard_le ι A z).trans_lt
    ((multiplicity_le_max ι A hz).trans_lt h))

/-- The second equivalence in A, with no projection hypothesis. -/
theorem fiberBound_iff :
    (⨆ z ∈ spectralSet ι A, (fiber ι A z).encard) < ⊤ ↔ maxMultiplicity ι A < ⊤ := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp h.ne
    refine lt_of_le_of_lt ?_ (ENat.natCast_lt_top (b*n))
    rw [ENat.natCast_mul]
    refine iSup₂_le fun z hz => ?_
    have hbz : (fiber ι A z).encard ≤ b := hb ▸
      (show (fiber ι A z).encard ≤ ⨆ w ∈ spectralSet ι A, (fiber ι A w).encard from
        le_iSup₂_of_le z hz le_rfl)
    exact (multiplicity_le_of_finite ι A (Set.finite_of_encard_le_coe hbz)).trans
      (by gcongr)
  · intro h
    exact lt_of_le_of_lt (iSup₂_le fun z hz =>
      (fiber_encard_le ι A z).trans (multiplicity_le_max ι A hz)) h

theorem minInputs_le {B : C(X, Mat K n m)} (hm : 0 < m) (h : Controllable A B) :
    minInputs A ≤ m :=
  sInf_le (show (m : ℕ∞) ∈ {w | ∃ b : ℕ, 0 < b ∧ w = (b : ℕ∞) ∧
    ∃ U : C(X, Mat K n b), Controllable A U} from ⟨m, hm, rfl, B, h⟩)

theorem minInputs_attained (h : minInputs A < ⊤) :
    ∃ b : ℕ, 0 < b ∧ minInputs A = (b : ℕ∞) ∧ ∃ U : C(X, Mat K n b), Controllable A U := by
  let S := {w : ℕ∞ | ∃ b : ℕ, 0 < b ∧ w = (b : ℕ∞) ∧
    ∃ U : C(X, Mat K n b), Controllable A U}
  change sInf S ∈ S
  apply csInf_mem
  by_contra hem
  change sInf S < ⊤ at h
  simp [Set.not_nonempty_iff_eq_empty.mp hem] at h

end Ensemble

