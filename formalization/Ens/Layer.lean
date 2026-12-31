module

public import Ens.Sufficient

/-! Uniform approximation modulo the joint discarded subspace on a retained graph. -/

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

variable {Ω Δ : Set (X × ℂ)} {P : Pol m}

def blind (D : C(X,Square n)) (Γ : Set (X × ℂ)) : Submodule ℂ C(X,V n) where
  carrier := {f | OnGraph D Γ n f}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' h h' x z hx := Submodule.add_mem _ (h x z hx) (h' x z hx)
  smul_mem' c _ h x z hx := Submodule.smul_mem _ c (h x z hx)

omit [CompactSpace X] in
theorem blind_closed (D : C(X,Square n)) (Γ) : IsClosed (blind D Γ : Set C(X,V n)) := by
  change IsClosed {f | OnGraph D Γ n f}
  simp only [OnGraph,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun z => isClosed_iInter fun _ =>
    (lost (op (D x)) z n).isClosed_of_finiteDimensional.preimage (continuous_eval_const x)

omit [CompactSpace X] in
theorem blind_graph (D : C(X,Square n)) : blind D (graph D) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  exact show f = 0 from ContinuousMap.ext fun x => joint_zero (enough_n (op (D x))) (fun z hz => hf x z hz)

def ModWorks (D : C(X,Square n)) (Ω) (B : Tuple X n m) (f : C(X,V n)) (ε : ℝ) :=
  ∃ P, Near (blind D Ω) (form D B P - f) ε

def Spans (D : C(X,Square n)) (Ω Δ) (B : Tuple X n m) :=
  ∀ f ∈ blind D Δ, ∀ ε > 0, ModWorks D Ω B f ε

theorem mod_near_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Submodule ℂ E) (ε : ℝ) : IsOpen {a | Near U a ε} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨b,hb,h⟩
  have hc : Continuous (fun x : E => x - a + b) := by fun_prop
  filter_upwards [hc.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖a - a + b‖ < ε by simpa))] with y hy
  exact ⟨_,hy,by simpa only [sub_add_cancel] using (SModEq.rfl (x := y-a)).add h⟩

theorem mod_works_open (D : C(X,Square n)) (Ω) (m) (f : C(X,V n)) (ε) :
    IsOpen {A : Tuple X n m | ModWorks D Ω A f ε} := by
  apply open_exists_fixed
  intro P
  exact (mod_near_open (blind D Ω) _).preimage ((form_cont D P).sub continuous_const)

theorem ModWorks.triangle (h : ModWorks D Ω B g δ) (hle : dist f g + δ < ε) :
    ModWorks D Ω B f ε := by
  obtain ⟨P,hp⟩ := h
  have hn : ‖g - f‖ < ε-δ := by rw [← dist_eq_norm,dist_comm]; linarith
  exact ⟨P,by rw [← sub_add_sub_cancel (form D B P) g f]
              exact (hp.add (near_of_lt hn)).mono (by linarith)⟩

def layerTuples (D : C(X,Square n)) (Δ) (ρ : Prop) (m : ℕ) :=
  {B : Tuple X n m | Fixed ρ _ B ∧ ∀ i, B i ∈ blind D Δ}

abbrev LayerTuples (D : C(X,Square n)) (Δ) (ρ : Prop) (m : ℕ) := ↥(layerTuples D Δ ρ m)

theorem layer_closed (D : C(X,Square n)) (Δ) (ρ) (m) : IsClosed (layerTuples D Δ ρ m) := by
  simp only [layerTuples,ofPred_and,ofPred_forall]
  exact (fixed_closed _).inter (isClosed_iInter fun i =>
    (blind_closed _ _).preimage (continuous_apply i))

instance : CompleteSpace (LayerTuples D Δ ρ m) := by
  have := layer_closed D Δ ρ m
  exact IsClosed.completeSpace_coe

theorem layer_generic
    (hw : ∀ B ∈ layerTuples D Δ ρ m, ∀ f ∈ blind D Δ, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ A ∈ layerTuples D Δ ρ m, dist A B < δ ∧ ModWorks D Ω A f ε) :
    ∃ B : Tuple X n m, Fixed ρ _ B ∧ Spans D Ω Δ B := by
  let T := LayerTuples D Δ ρ m
  let : Nonempty T := ⟨0,fun _ => star_zero _,fun _ => Submodule.zero_mem _⟩
  have hg : ∀ᶠ B : T in residual _, ∀ f : blind D Δ, ∀ ε > 0, ModWorks D Ω B.val f.val ε := by
    refine generic_requests (P := fun B : T => fun f : blind D Δ => ModWorks D Ω B.val f.val)
      (fun _ _ _ => (mod_works_open _ _ _ _ _).preimage continuous_subtype_val) ?_
      (fun _ _ _ _ _ _ h h' => h'.triangle h)
    intro f ε he B
    apply Metric.mem_closure_iff.mpr
    intro δ hd
    obtain ⟨A,hA,hd',ha⟩ := hw _ B.property _ f.property _ _ he hd
    exact ⟨⟨A,hA⟩,ha,by rw [dist_comm]; exact hd'⟩
  obtain ⟨B,hB⟩ := (dense_of_mem_residual hg).nonempty
  exact ⟨B.val,B.property.1,fun f hf => hB ⟨f,hf⟩⟩

end Primary
end Ensemble

