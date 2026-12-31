module

public import Ens.Levels

/-! Switches whose only changes occur at levels in a prescribed open set. -/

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

structure Switch (U : Set ℝ) (θ : ℝ → ℝ) : Prop where
  cont : Continuous θ
  off : ∀ x ∉ U, (θ =ᶠ[𝓝 x] 0) ∨ (θ =ᶠ[𝓝 x] 1)

variable {θ ψ : ℝ → ℝ}

theorem Switch.one : Switch U 1 := ⟨continuous_const,fun _ _ => .inr .rfl⟩

theorem Switch.rev (h : Switch U θ) : Switch U (1-θ) := by
  refine ⟨continuous_const.sub h.cont,fun x hx => ?_⟩
  rcases h.off x hx with he | he
  · right
    simpa using (EventuallyEq.rfl (f := (1 : ℝ → ℝ))).sub he
  · left
    simpa using (EventuallyEq.rfl (f := (1 : ℝ → ℝ))).sub he

theorem Switch.mul (h : Switch U θ) (g : Switch U ψ) : Switch U (θ*ψ) := by
  refine ⟨h.cont.mul g.cont,fun x hx => ?_⟩
  rcases h.off x hx with he | he <;> rcases g.off x hx with hf | hf <;>
    first | (left; simpa using he.mul hf) | (right; simpa using he.mul hf)

theorem switch_exists (hU : IsOpen U) (hc : t ∈ U) (ha : a < t) (hb : t < b) :
    ∃ θ, Switch U θ ∧ (∀ x, θ x ∈ Icc 0 1) ∧ (∀ x ≤ a, θ x = 0) ∧
      (∀ x ≥ b, θ x = 1) := by
  obtain ⟨l,r,⟨hl,hr⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hU.inter isOpen_Ioo).mem_nhds ⟨hc,ha,hb⟩)
  obtain ⟨u,hu,hu'⟩ := exists_between hl
  obtain ⟨w,hw,hw'⟩ := exists_between hr
  obtain ⟨θ,hθ,hψ,hg⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := u))
    (isClosed_Ici (a := w)) (disjoint_left.mpr fun x hx hx' =>
      (hu'.trans hw).not_ge (hx'.trans hx))
  refine ⟨θ,⟨θ.continuous,fun x hx => ?_⟩,hg,fun x hx => hθ (hx.trans
    (h ⟨hu,hu'.trans hr⟩).2.1.le),fun x hx => hψ ((h ⟨hl.trans hw,hw'⟩).2.2.le.trans hx)⟩
  by_cases hxu : x < u
  · exact .inl (eventuallyEq_of_mem (Iic_mem_nhds hxu) hθ)
  have hwx : w < x := lt_of_not_ge fun hxw => hx (h ⟨hu.trans_le (le_of_not_gt hxu),
    hxw.trans_lt hw'⟩).1
  exact .inr (eventuallyEq_of_mem (Ici_mem_nhds hwx) hψ)

inductive Model (τ : ℂ → ℝ) (U : Set ℝ) (L : ℕ) {m : ℕ} : (ℂ → Col L m) → Prop
  | atom {θ : ℝ → ℝ} (h : Switch U θ) (P : Pol m) :
      Model τ U L (fun z => θ (τ z) • jets L P z)
  | add {f g} (hf : Model τ U L f) (hg : Model τ U L g) : Model τ U L (f+g)

theorem Model.cont (h : Model τ U L v) (hc : Continuous τ) : Continuous v := by
  induction h with
  | atom h P => exact (h.cont.comp hc).smul (jets_cont _ _)
  | add _ _ f g => exact f.add g

theorem Model.scale (h : Model τ U L v) (hθ : Switch U θ) :
    Model τ U L (fun z => θ (τ z) • v z) := by
  induction h with
  | atom h P => simpa only [Pi.mul_apply,mul_smul] using Model.atom (τ := τ) (L := L) (hθ.mul h) P
  | add _ _ f g =>
    simp only [Pi.add_apply,smul_add]
    exact f.add g

theorem Model.poly (P : Pol m) : Model τ U L (jets L P) := by
  simpa using Model.atom (τ := τ) (U := U) (L := L) Switch.one P

end Trunc
end Ensemble

