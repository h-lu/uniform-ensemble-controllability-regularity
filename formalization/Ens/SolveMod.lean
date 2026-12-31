module

public import Ens.EdgeRank

/-! Continuous solution of the higher-coefficient equation with zero correction on the boundary. -/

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

open Ensemble.Selection

variable {Y : Type*} [MetricSpace Y] {S H W : Set Y} {d : ℕ}
  {R : ColumnsBasis D Γ ρ z k} {J : Ground K ρ}

theorem solve_mod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E]
    [Nonempty Y] [ParacompactSpace Y] {P Q : Submodule ℂ F} (hQ : IsClosed (Q : Set F))
    {A : Y → E →ₗ[ℂ] F} (hc : ∀ v, Continuous fun y => A y v)
    (hp : ∀ y v, A y v ∈ P) (ho : ∀ y f, f ∈ P → ∃ v, f - A y v ∈ Q)
    {b : Y → F} (hb : Continuous b) (hm : ∀ y, b y ∈ P) :
    ∃ g : C(Y,E), (∀ y, b y - A y (g y) ∈ Q) ∧ ∀ y, b y ∈ Q → g y = 0 := by
  let W := P.map Q.mkQ
  let L (y) : E →L[ℂ] W := (LinearMap.codRestrict W (Q.mkQ.comp (A y))
    (fun v => ⟨_,hp y v,rfl⟩)).toContinuousLinearMap
  have hL : Continuous L := by
    apply continuous_clm_apply.mpr
    intro v
    exact (Q.mkQL.continuous.comp (hc v)).subtype_mk _
  have hs (y) : Function.Surjective (L y) := by
    rintro ⟨w,f,hf,rfl⟩
    obtain ⟨v,hv⟩ := ho y f hf
    exact ⟨v,Subtype.ext ((Submodule.Quotient.eq Q).mpr hv).symm⟩
  let y₀ := Classical.arbitrary Y
  let := FiniteDimensional.of_surjective (L y₀).toLinearMap (hs y₀)
  obtain ⟨R,hR,hR'⟩ := right_operators hL hs
  let c : C(Y,W) := ⟨fun y => ⟨Q.mkQ (b y),b y,hm y,rfl⟩,
    (Q.mkQL.continuous.comp hb).subtype_mk _⟩
  refine ⟨⟨fun y => R y (c y),hR.clm_apply c.continuous⟩,fun y =>
    (Submodule.Quotient.eq Q).mp (congrArg Subtype.val (hR' y (c y)).symm),fun y h => ?_⟩
  have he : c y = 0 := Subtype.ext (show Q.mkQ (b y) = 0 from
    (LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])))
  change R y (c y) = _
  rw [he,map_zero]

variable [NeZero L] [Nonempty Y] [ParacompactSpace Y]

theorem correct_high (h : Setting D Γ ρ L m)
    {A : Y → Tuple X n m} (ha : Continuous A) (hr : ∀ y, RankAt D Γ z (A y))
    {v : Y → Col L m} (hv : Continuous v) (h₀ : ∀ y, mix (A y) (lead (v y)) ∈ slice D Γ z 1) :
    ∃ w : C(Y,Col L m), (∀ y, appJ D z (A y) (w y) ∈ slice D Γ z L ∧
      lead (w y) = lead (v y)) ∧ ∀ y, appJ D z (A y) (v y) ∈ slice D Γ z L → w y = v y := by
  let E (y) := (appJ D z (A y)).comp (raise (L := L) z)
  have hE (u) : Continuous (fun y => E y u) := appJ_cont D continuous_const ha continuous_const
  have hp (y u) : E y u ∈ slice D Γ z 1 := by
    have he := appJ_lead D Γ z (A y) (raise z u)
    rw [lead_raise,map_zero,SModEq.zero] at he
    exact he
  have hb (y) : appJ D z (A y) (v y) ∈ slice D Γ z 1 :=
    SModEq.zero.mp ((appJ_lead D Γ z (A y) (v y)).trans (SModEq.zero.mpr (h₀ y)))
  obtain ⟨g,hg,hg'⟩ := solve_mod (slice_closed D Γ z L) hE hp
    (fun y f hf => (hr y).higher h.size hf) (appJ_cont D continuous_const ha hv) hb
  refine ⟨⟨fun y => v y - raise z (g y),
    hv.sub (LinearMap.continuous_of_finiteDimensional _ |>.comp g.continuous)⟩,
    fun y => ⟨?_,?_⟩,fun y hh => ?_⟩
  · simp only [ContinuousMap.coe_mk,map_sub]
    exact hg y
  · simp only [ContinuousMap.coe_mk,map_sub,lead_raise,sub_zero]
  · simp only [ContinuousMap.coe_mk,hg' y hh,map_zero,sub_zero]

end Primary
end Ensemble

