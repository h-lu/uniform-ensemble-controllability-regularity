module

public import Ens.FreeColumns

/-! Making quotient matrices surjective along prescribed boundary directions. -/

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

variable [CompactSpace Y] {U₀ : Y → Col L m}

def edgeSpace (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (z : ℂ) (S : Set Y)
    (U : Y → Col L m) : Set C(Y,Tuple X n m) :=
  {A | (∀ t, Fixed ρ _ (A t)) ∧ ∀ t ∈ S, appJ D z (A t) (U t) ∈ slice D Γ z L}

abbrev EdgeSpace (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (z : ℂ) (S : Set Y)
    (U : Y → Col L m) := ↥(edgeSpace D Γ ρ z S U)

omit [CompactSpace Y] in
theorem edge_closed (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (z : ℂ) (S : Set Y)
    (U : Y → Col L m) : IsClosed (edgeSpace D Γ ρ z S U) := by
  unfold edgeSpace
  simp only [ofPred_and,ofPred_forall]
  exact (isClosed_iInter fun t => (fixed_closed ρ).preimage (continuous_eval_const t)).inter
    (isClosed_iInter fun t => isClosed_iInter fun _ => (slice_closed D Γ z L).preimage
      (appJ_cont D continuous_const (continuous_eval_const t) continuous_const))

instance : CompleteSpace (EdgeSpace D Γ ρ z S U₀) := by
  have := edge_closed D Γ ρ z S U₀
  exact IsClosed.completeSpace_coe

theorem metric_baire (E : Type*) [MetricSpace E] [CompleteSpace E] : BaireSpace E := inferInstance

variable [NeZero L]

theorem edge_residual (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)
    (hp : Patches d S) (hR : Room K k (m-1) d)
    (hu : Continuous U₀) (hs : ∀ t ∈ S, Fixed ρ _ (U₀ t)) (hlead : ∀ t ∈ S, lead (U₀ t) ≠ 0) :
    ∀ᶠ A : EdgeSpace D Γ ρ z S U₀ in residual _, ∀ t ∈ S, R.matrix J (A.val t) ∈ full K k m := by
  cases m with
  | zero => exact (Nat.not_lt_zero _ h.inputs).elim
  | succ m =>
    apply hp.combine (lead.continuous_of_finiteDimensional.comp hu) hlead
    intro W _ hw hw' i hi
    apply residual_of_dense_open
    · let := isCompact_iff_compactSpace.mp hw
      have ho : IsOpen {A : EdgeSpace D Γ ρ z S U₀ |
          ∀ t : W, R.matrix J (A.val t) ∈ full K k (m+1)} := by
        apply all_open
        exact full_open.preimage ((R.matrix_cont J).comp
          ((continuous_subtype_val.comp continuous_fst).eval (continuous_subtype_val.comp continuous_snd)))
      simpa only [Subtype.forall] using ho
    intro A
    refine Metric.mem_closure_iff (a := A) (s := {A : EdgeSpace D Γ ρ z S U₀ |
      ∀ t ∈ W, R.matrix J (A.val t) ∈ full K k (m+1)}) |>.mpr ?_
    intro ε he
    obtain ⟨G,hG,hG',hfull⟩ := change_chart h hz R J hR hu hs hw hw' hi
      A.val.continuous A.property.1 he
    have hm : A.val + G ∈ edgeSpace D Γ ρ z S U₀ := by
      refine ⟨fun t hr => ?_,fun t ht => ?_⟩
      · rw [ContinuousMap.add_apply,star_add,A.property.1 t hr,(hG t).1 hr]
      · rw [ContinuousMap.add_apply,appJ_plus]
        exact Submodule.add_mem _ (A.property.2 _ ht) (hG' t ht)
    refine ⟨⟨A.val+G,hm⟩,?_,?_⟩
    · exact hfull
    change dist A.val (A.val + G) < ε
    refine (ContinuousMap.dist_lt_iff he).mpr fun t => ?_
    simp only [ContinuousMap.add_apply,dist_self_add_right]
    exact (hG t).2

theorem edge_rank (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)
    (hc : IsClosed S) (hp : Patches d S) (hR : Room K k (m-1) d)
    (hu : Continuous U₀) (hs : ∀ t ∈ S, Fixed ρ _ (U₀ t))
    (he : 0 < ε) (hB : Fixed ρ _ B) (hU : ∀ t ∈ S, Choice D Γ B ε z (U₀ t)) :
    ∃ A : C(Y,Tuple X n m), (∀ t, Fixed ρ _ (A t) ∧ dist (A t) B < ε) ∧
      ∀ t ∈ S, appJ D z (A t) (U₀ t) ∈ slice D Γ z L ∧
        R.matrix J (A t) ∈ full K k m := by
  obtain ⟨C,hC,hC'⟩ := solve_choices h hc continuous_const hu he hU
  let P : EdgeSpace D Γ ρ z S U₀ :=
    ⟨⟨fun t => symmPart ρ (C t),(symm_cont ρ).comp C.continuous⟩,fun _ => symmPart_fixed _ _,
      fun t ht => symm_relation h hz (hs t ht) (hC' t ht)⟩
  have hsmall : P.val ∈ ball (ContinuousMap.const Y B) ε :=
    mem_ball.mpr ((ContinuousMap.dist_lt_iff he).mpr fun t =>
      (symmPart_dist hB _).trans_lt (hC t))
  have := metric_baire (EdgeSpace D Γ ρ z S U₀)
  have hd := dense_of_mem_residual (edge_residual h hz R J hp hR hu hs (fun t ht => (hU t ht).1))
  obtain ⟨A,hA,ha⟩ := mem_closure_iff.mp (hd P)
    (Subtype.val ⁻¹' ball (ContinuousMap.const Y B) ε)
    (isOpen_ball.preimage continuous_subtype_val) hsmall
  exact ⟨A.val,fun t => ⟨A.property.1 t,(ContinuousMap.dist_lt_iff he).mp (mem_ball.mp
    (show A.val ∈ ball (ContinuousMap.const Y B) ε from hA)) t⟩,fun t ht =>
    ⟨A.property.2 t ht,ha t ht⟩⟩

end Primary
end Ensemble

