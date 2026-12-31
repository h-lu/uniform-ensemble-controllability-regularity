module

public import Ens.Leading

/-! Continuous extension of admissible jet directions across an interval or square. -/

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

variable [NeZero L]

omit [NeZero L] in
theorem symm_jet (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z) (hB : Fixed ρ _ B)
    (hu : appJ D z B u ∈ slice D Γ z L) :
    appJ D z B (symmPart ρ u) ∈ slice D Γ z L := by
  unfold symmPart
  split
  · have hs := star_slice h.drift h.sym ‹ρ› hu
    rw [star_appJ h.drift ‹ρ›,hB ‹ρ›,show conj z = z from hz ‹ρ›] at hs
    rw [← Complex.coe_smul _ u,← Complex.coe_smul _ (star u),map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hs)
  exact hu

theorem lead_symm (ρ) (u : Col L m) : lead (symmPart ρ u) = symmPart ρ (lead u) := by
  unfold symmPart
  split <;> rfl

theorem point_direction (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (J : Ground K ρ) (hB : Fixed ρ _ B) (hr : RankAt D Γ z B) (hk : width D Γ z < m) :
    ∃ u : Col L m, Fixed ρ _ u ∧ lead u ≠ 0 ∧ appJ D z B u ∈ slice D Γ z L := by
  obtain ⟨R⟩ := columns_basis h hz hB hr rfl
  let M := mult (R.matrix J B)
  have hn : ¬Function.Injective M := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    exact hk.not_ge (by simpa [ListVec] using hd)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨a,ha,hne⟩ := hn
  obtain ⟨u,hu,hv⟩ := hr.relation (L := L) h.size ((R.mix_zero J hB _).mp ha)
  exact ⟨symmPart ρ u,symmPart_fixed _ _,by
    rw [lead_symm,hu,symm_fix (J.up_fixed _)]
    exact J.up_ne.mpr hne,symm_jet h hz hB hv⟩

variable [CompactSpace Y] [ContractibleSpace Y] {U₀ : Y → Col L m} {e : ℕ}

theorem extend_choices (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (J : Ground K ρ) (hx : Side S H) (hp : Patches e S)
    (hR : Room K (width D Γ z) (m-1) e) (ht : Fits Y d)
    (hR' : Room K (width D Γ z) m d) (hd : d ≤ finrank ℝ K) (hk : width D Γ z < m)
    (hu : Continuous U₀) (hs : ∀ t ∈ S, Fixed ρ _ (U₀ t))
    (he : 0 < ε) (hB : Fixed ρ _ B) (hr : RankAt D Γ z B)
    (hU : ∀ t ∈ S, Choice D Γ B ε z (U₀ t)) :
    ∃ (V : C(Y,Col L m)) (c : Y → ℂ), ContinuousOn c S ∧ (∀ t ∈ H, c t = 1) ∧
      (∀ t ∈ S, c t ≠ 0 ∧ V t = c t • U₀ t) ∧
      ∀ t, Fixed ρ _ (V t) ∧ Choice D Γ B ε z (V t) := by
  obtain ⟨R⟩ := columns_basis h hz hB hr rfl
  obtain ⟨A,a,c,hc,hc',hS,hA⟩ := choose_lead h hz R J hx hp hR ht hR' hd hk hu hs he hB hU
  obtain ⟨u,h₀⟩ := extend_on hx.closed (hc.smul hu.continuousOn)
  let v t := u t + flat L (a t - lead (u t))
  have hv : Continuous v := u.continuous.add ((flat L).continuous_of_finiteDimensional.comp
    (a.continuous.sub (lead.continuous_of_finiteDimensional.comp u.continuous)))
  have hv' (t) : lead (v t) = a t := by rw [show v _ = _ from rfl,map_add,lead_flat,add_sub_cancel]
  have hvS t (ht : t ∈ S) : v t = c t • U₀ t := by
    unfold v
    rw [show u t = c t • U₀ t from h₀ ht,map_smul,(hS t ht).2.2.1,sub_self,map_zero,add_zero]
  obtain ⟨w,hw,hw'⟩ := correct_high h A.continuous (fun t => (hA t).2.2.1) hv
    (fun t => by rw [hv']; exact (hA t).2.2.2.2.2)
  refine ⟨⟨fun t => symmPart ρ (w t),(symm_cont ρ).comp w.continuous⟩,c,hc,hc',
    fun t ht => ⟨(hS _ ht).1,?_⟩,fun t => ⟨symmPart_fixed _ _,?_,A t,(hA t).2.1,
      symm_jet h hz (hA t).1 (hw t).1⟩⟩
  · have hm : appJ D z (A t) (v t) ∈ slice D Γ z L := by
      rw [hvS t ht,map_smul]; exact Submodule.smul_mem _ _ (hS _ ht).2.2.2
    change symmPart ρ (w t) = _
    rw [hw' t hm,hvS _ ht]
    exact symm_fix fun r => by rw [star_smul,(hS _ ht).2.1 r,hs _ ht r]
  · change lead (symmPart ρ (w t)) ≠ 0
    rw [lead_symm,(hw t).2,hv',symm_fix (hA t).2.2.2.1]
    exact (hA t).2.2.2.2.1

end Primary
end Ensemble

