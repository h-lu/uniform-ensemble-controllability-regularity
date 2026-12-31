module

public import Ens.CriticalChoice

/-! Baire approximation for all continuous targets by one tuple of columns. -/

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

theorem generic_works (h : Setting D Γ ρ L m)
    (hr : Dense {B : Fam D Γ ρ L F B₀ | ∀ z, RankAt D Γ z B.val})
    (hw : ∀ (B : Fam D Γ ρ L F B₀), (∀ z, RankAt D Γ z B.val) →
      ∀ (f : C(X,V n)) ε δ, 0 < ε → 0 < δ →
      ∃ A : Tuple X n m, A ∈ family D Γ ρ L F B.val ∧ dist A B.val < δ ∧
        Works D Γ L A f ε) :
    Dense {B : Fam D Γ ρ L F B₀ | Generates D Γ L B.val} := by
  apply dense_of_mem_residual
  refine generic_requests (P := fun B : Fam D Γ ρ L F B₀ => Works D Γ L B.val)
    (fun f ε _ => (works_open D h.compact L m f ε).preimage continuous_subtype_val)
    (fun f ε he => ?_) (fun _ _ _ _ _ _ h h' => works_triangle h' h)
  intro B
  apply Metric.mem_closure_iff.mpr
  intro δ hd
  obtain ⟨C,hC,hc⟩ := Metric.mem_closure_iff.mp (hr B) _ (half_pos hd)
  obtain ⟨A,hA,ha,hw⟩ := hw C hC f ε _ he (half_pos hd)
  let A' : Fam D Γ ρ L F B₀ := ⟨A,hA.1,C.property.2.trans hA.2⟩
  exact ⟨A',hw,(dist_triangle _ C _).trans_lt
    ((add_lt_add hc (show dist C A' < _ from by rw [dist_comm]; exact ha)).trans_eq (add_halves δ))⟩

theorem strict_works (h : Setting D Γ ρ L m) (hk : ∀ z, width D Γ z < m) (B₀ : Tuple X n m) :
    Dense {B : Fam D Γ ρ L ∅ B₀ | Generates D Γ L B.val} := by
  let : NeZero L := ⟨h.positive.ne'⟩
  apply generic_works h (strict_rank h hk B₀)
  intro B hr f ε δ he hd
  obtain ⟨A,hA,ha,hg⟩ := strict_request h B.property.1 hr
    (fun _ he => strict_selectable h B.property.1 hr hk he) f he hd
  exact ⟨A,⟨hA,fun _ hm => hm.elim⟩,ha,hg⟩

theorem strict_close (h : Setting D Γ ρ L m) (hk : ∀ z, width D Γ z < m)
    (hB : Fixed ρ _ B₀) (he : 0 < ε) :
    ∃ B : Tuple X n m, Fixed ρ _ B ∧ dist B B₀ < ε ∧ Generates D Γ L B := by
  let A : Fam D Γ ρ L ∅ B₀ := ⟨B₀,self_family hB⟩
  obtain ⟨B,hb,hb'⟩ := Metric.mem_closure_iff.mp (strict_works h hk B₀ A) _ he
  exact ⟨B.val,B.property.1,by rw [dist_comm]; exact hb',hb⟩

theorem critical_works (h : Setting D (graph D) ρ 1 m) (ht : ThinTest D m)
    (hB : Fixed ρ _ B₀) (hr : ∀ z ∈ axisPart ρ D, RankAt D (graph D) z B₀) :
    ∃ B : Tuple X n m, Fixed ρ _ B ∧ Generates D (graph D) 1 B := by
  let A : Fam D (graph D) ρ 1 (axisPart ρ D) B₀ := ⟨B₀,self_family hB⟩
  have hd := generic_works h (critical_rank h ht hr) (fun B hr f _ _ he hd =>
    critical_request h ht B.property.1 hr
      (fun _ hδ => critical_selectable h ht B.property.1 hr hδ) f he hd)
  obtain ⟨B,hb,_⟩ := Metric.mem_closure_iff.mp (hd A) _ zero_lt_one
  exact ⟨B.val,B.property.1,hb⟩

end Primary
end Ensemble

