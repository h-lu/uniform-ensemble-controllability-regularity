module

public import Ens.Axis

/-! Combining all real-axis coefficient requests for one direction. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

variable {G H : ℝ → ℝ → ℂ} {h : ℝ → ℂ}

variable {ρ : Prop}

def mixMap (y : Dir ρ Z L m) (A : Pol m) (c : C(ℂ,Jet L)) : C(Z,Col L m) :=
  ⟨fun z => mix (y.val z) A c z,
    ((jets_cont _ _).comp continuous_subtype_val).add
      (times_cont_on y.val.continuous (c.continuous.comp continuous_subtype_val))⟩

theorem mixMap_add (y : Dir ρ Z L m) (A B : Pol m) (a b : C(ℂ,Jet L)) :
    mixMap y (A+B) (a+b) = mixMap y A a + mixMap y B b := by
  apply ContinuousMap.ext
  intro z
  simp only [mixMap,mix,ContinuousMap.coe_mk,ContinuousMap.add_apply,jets_add,scalar_add]
  abel

@[simp] theorem mixMap_zero (y : Dir ρ Z L m) : mixMap y 0 0 = 0 := by
  apply ContinuousMap.ext
  intro z
  simp [mixMap,mix]

def CanApprox (K : Set ℂ) (y : Dir ρ Z L m) (H : C(Z,Col L m)) :=
  ∀ ε > 0, ∃ (A : Pol m) (c : C(ℂ,Jet L)), EqOn c 0 K ∧
    ∀ z : Z, dist (mixMap y A c z) (H z) < ε

theorem CanApprox.add {K : Set ℂ} {y : Dir ρ Z L m} {H G : C(Z,Col L m)}
    (h : CanApprox K y H) (g : CanApprox K y G) : CanApprox K y (H+G) := by
  intro ε he
  obtain ⟨A,a,ha,hA⟩ := h _ (half_pos he)
  obtain ⟨B,b,hb,hB⟩ := g _ (half_pos he)
  refine ⟨A+B,a+b,fun z hz => ?_,fun z => ?_⟩
  · rw [ContinuousMap.add_apply,ha hz,hb hz,Pi.zero_apply,add_zero]
  · rw [mixMap_add,ContinuousMap.add_apply,ContinuousMap.add_apply]
    exact (dist_add_add_le _ _ _ _).trans_lt
      ((add_lt_add (hA z) (hB z)).trans_eq (add_halves _))

def AxisAll (y : Dir ρ Z L m) := ∀ i H ε, 0 < ε → axisReq i y H ε

theorem AxisAll.prefix {y : Dir ρ Z L m} (hy : AxisAll y) (H : C(Z,Col L m))
    (n : ℕ) (hn : n ≤ L) (he : 0 < ε) :
    ∃ (A : Pol m) (a : C(ℂ,Jet L)), ∀ z ∈ axis Z,
      ∀ k (j : Fin L), j.val < n → ‖mixMap y A a z k j - H z k j‖ < ε := by
  induction n generalizing ε with
  | zero => exact ⟨0,0,fun _ _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨A,a,hA⟩ := ih (by omega) (half_pos he)
    let i : Fin L := ⟨n,hn⟩
    obtain ⟨B,c,hc,hB⟩ := hy i (H-mixMap y A a) _ (half_pos he)
    let b : C(ℂ,Jet L) := ⟨c,hc⟩
    refine ⟨A+B,a+b,fun z hz k j hj => ?_⟩
    rw [mixMap_add,ContinuousMap.add_apply,Pi.add_apply,Pi.add_apply]
    have hb := hB z hz k j (by change j.val ≤ n; omega)
    change ‖mixMap y B b z k j - _‖ < _ at hb
    by_cases heq : i = j
    · subst j
      simp only [ite_true,ContinuousMap.sub_apply,Pi.sub_apply] at hb
      rw [add_comm,← sub_sub_eq_add_sub]
      exact hb.trans (half_lt_self he)
    · simp only [ite_eq_right heq,sub_zero] at hb
      rw [add_sub_right_comm]
      have hj' : j.val < n := by
        have : n ≠ j.val := fun e => heq (Fin.ext e)
        omega
      exact (norm_add_le _ _).trans_lt
        ((add_lt_add (hA z hz k j hj') hb).trans_eq (add_halves _))

theorem AxisAll.approx {y : Dir ρ Z L m} (hy : AxisAll y) (H : C(Z,Col L m)) (he : 0 < ε) :
    ∃ (A : Pol m) (a : C(ℂ,Jet L)), ∀ z ∈ axis Z, dist (mixMap y A a z) (H z) < ε := by
  obtain ⟨A,a,hA⟩ := hy.prefix H L le_rfl he
  refine ⟨A,a,fun z hz => ?_⟩
  rw [dist_eq_norm]
  exact (pi_norm_lt_iff he).mpr fun k => (pi_norm_lt_iff he).mpr fun j => hA _ hz k j j.isLt

end Trunc
end Ensemble

