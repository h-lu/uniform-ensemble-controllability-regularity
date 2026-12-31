module

public import Ens.Reserved

/-! Passing from a continuous selection to a single polynomial request for fixed columns. -/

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

variable [NeZero L]

def Selectable (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop)
    (L : ℕ) [NeZero L] (B : Tuple X n m) (Z : Set ℂ) (ε : ℝ) :=
  ∃ U : ℂ → Col L m, Continuous U ∧ SymOn ρ (disc D) U ∧
    ∀ z ∈ Z, Choice D Γ B ε z (U z)

theorem selectable_open (h : Setting D Γ ρ L m) (B : Tuple X n m)
    (hz : IsClosed Z) (δ : ℝ) :
    IsOpen {y : Dir ρ (disc D) L m | ∀ z : disc D, z.val ∈ Z → Choice D Γ B δ z (y.val z)} := by
  let T := Dir ρ (disc D) L m × disc D
  have hc : Continuous (fun p : T => p.2.val) := continuous_subtype_val.comp continuous_snd
  apply all_open
  convert (hz.isOpen_compl.preimage hc).union
    ((choice_open h B δ).preimage (hc.prodMk Dir.eval_cont)) using 1
  ext p
  simp [imp_iff_not_or]
  rfl

theorem realize_request (h : Setting D Γ ρ L m) (hM : Active D Γ ∅ Γ L M)
    (hF : IsClosed F) (hF' : SymSet ρ F) (hz : IsClosed Z) (hz' : SymSet ρ Z)
    (hFZ : Disjoint F Z) (hZ : Z ⊆ disc D) (hB : Fixed ρ _ B)
    (hd : 0 < δ) (hc : Selectable D Γ ρ L B Z δ)
    {R : Set ℂ} (hR : (disc D) \ R ⊆ Z) {H : C(disc D,Col L m)} (P : Pol m)
    (hg : Dense {y : Dir ρ (disc D) L m | CanApprox R y H})
    (hpass : ∀ A, dist A B ≤ Active.cost n M * δ → Pass D Γ A (H + jetMap D L P) f ε) :
    ∃ A, A ∈ family D Γ ρ L F B ∧ dist A B ≤ Active.cost n M * δ ∧ Works D Γ L A f ε := by
  obtain ⟨U,hu,hu',hU⟩ := hc
  let y := asDir ρ (disc D) hu.continuousOn hu'
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff.mp (hg y) _ (selectable_open h B hz δ)
    (fun z hz => hU z hz)
  obtain ⟨V,hV,hV',he⟩ := v.extend (disc_compact D) (disc_sym D ρ)
  have hvz : ∀ z ∈ Z, Choice D Γ B δ z (V z) := fun z hz => by
    rw [he ⟨z,hZ hz⟩]
    exact hv ⟨z,hZ hz⟩ hz
  obtain ⟨A,hA,hb,hg'⟩ := realize h hM hd hF hF' hz hz' hFZ hV
    (fun hr z hz => hV' hr z (hZ hz)) hB hvz
  refine ⟨A,hA,hb,pass_works h.compact h.sub (hpass A hb) hv' fun z hz => ?_⟩
  rw [← he]
  exact hg' z (hR ⟨z.property,hz⟩)

theorem prod_stable {E T : Type*} [MetricSpace E] [MetricSpace T] {P : E → T → Prop}
    (ho : IsOpen {q : E × T | P q.1 q.2}) {b : E} {g : T} (h : P b g) :
    ∃ r > 0, ∀ a f, dist a b < r → dist f g < r → P a f := by
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho (b,g) h
  exact ⟨r,hr,fun a f ha hf => hr' (show (a,f) ∈ ball (b,g) r from
    mem_ball.mpr (max_lt ha hf))⟩

omit [NeZero L] in
theorem pass_stable (h : Setting D Γ ρ L m) (hr : ∀ z, RankAt D Γ z B)
    (f : C(X,V n)) (he : 0 < ε) :
    ∃ (G : C(ℂ,Col L m)) (r : ℝ), 0 < r ∧
      ∀ A H, dist A B < r → dist H (onDisc D G) < r → Pass D Γ A H f ε := by
  obtain ⟨G,hG⟩ := pass_of_rank h hr f he
  exact ⟨G,prod_stable (P := fun A H => Pass D Γ A H f ε) (pass_open D h.compact m L f ε) hG⟩


theorem strict_request (h : Setting D Γ ρ L m) (hB : Fixed ρ _ B)
    (hr : ∀ z, RankAt D Γ z B)
    (hc : ∀ δ > 0, Selectable D Γ ρ L B (disc D) δ)
    (f : C(X,V n)) (he : 0 < ε) (hd : 0 < δ) :
    ∃ A, Fixed ρ _ A ∧ dist A B < δ ∧ Works D Γ L A f ε := by
  obtain ⟨G,r,hr',hp⟩ := pass_stable h hr f he
  obtain ⟨M,hM⟩ := h.active
  let d := min r δ / 2 / Active.cost n M
  have hp' := lt_min hr' hd
  have hd' : 0 < d := div_pos (half_pos hp') hM.pos
  have hcost : Active.cost n M * d < min r δ := by
    rw [show d = _ from rfl,mul_div_cancel₀ _ hM.pos.ne']
    exact half_lt_self hp'
  have hg : Dense {y : Dir ρ (disc D) L m | CanApprox ∅ y (onDisc D G)} :=
    dense_of_mem_residual ((unrestricted_generic (L := L) (m := m) (disc_sym D ρ)).mono
      fun _ hy => hy _)
  obtain ⟨A,hA,hA',hw⟩ := realize_request (f := f) (ε := ε) h hM isClosed_empty
    (fun _ _ h => h.elim) (disc_compact D).isClosed (disc_sym D ρ)
    (by simp) Subset.rfl hB hd' (hc d hd') sdiff_subset 0 hg (fun A hA => by
      have hj : jetMap D L (0 : Pol m) = 0 :=
        ContinuousMap.ext fun _ => jets_zero _ _
      rw [hj,add_zero]
      exact hp A _ (hA.trans_lt (lt_min_iff.mp hcost).1) (by simpa using hr'))
  exact ⟨A,hA.1,hA'.trans_lt (lt_min_iff.mp hcost).2,hw⟩

omit [NeZero L] in
theorem critical_request (h : Setting D Γ ρ 1 m) (ht : ThinTest D m)
    (hB : Fixed ρ _ B) (hr : ∀ z, RankAt D Γ z B)
    (hc : ∀ δ > 0, ∃ M > 0, ∀ Z : Set ℂ, IsCompact Z → SymSet ρ Z →
      Disjoint (stiff D B M ∪ axisPart ρ D) Z → Z ⊆ disc D → Selectable D Γ ρ 1 B Z δ)
    (f : C(X,V n)) (he : 0 < ε) (hd : 0 < δ) :
    ∃ A, A ∈ family D Γ ρ 1 (axisPart ρ D) B ∧ dist A B < δ ∧ Works D Γ 1 A f ε := by
  obtain ⟨G,r,hr',hp⟩ := pass_stable h hr f he
  obtain ⟨M,hM⟩ := h.active
  let d := min r δ / 2 / Active.cost n M
  have hp' := lt_min hr' hd
  have hd' : 0 < d := div_pos (half_pos hp') hM.pos
  have hcost : Active.cost n M * d < min r δ := by
    rw [show d = _ from rfl,mul_div_cancel₀ _ hM.pos.ne']
    exact half_lt_self hp'
  obtain ⟨R,hR,hsel⟩ := hc d hd'
  obtain ⟨P,H,N,W,hk,hcn,hw,hw',hsub,hwn,hH,hp'⟩ :=
    reserve D (planar_stiff ht h.inputs h.drift hB hR) G hr'
  let Z := disc D \ W
  have hz : IsCompact Z := (disc_compact D).diff hw
  have hsz : SymSet ρ Z := fun hr z hz => ⟨disc_sym D ρ hr z hz.1,
    fun he => hz.2 (by simpa using hw' hr _ he)⟩
  have hdz : Disjoint (stiff D B R ∪ axisPart ρ D) Z :=
    disjoint_left.mpr fun _ h' hz => hz.2 (hsub h')
  have hg : Dense {y : Dir ρ (disc D) 1 m | CanApprox N y H} :=
    dense_of_mem_residual ((relative_generic (m := m) (disc_sym D ρ)).mono fun y hy =>
      hy N hk hcn (fun hr z hz him => hwn (hsub (Or.inr ⟨hz,hr,him⟩))) H hH)
  obtain ⟨A,hA,hA',ha⟩ := realize_request (f := f) (ε := ε) h hM
    (axis_compact ρ D).isClosed (axis_sym ρ D) hz.isClosed hsz (hdz.mono_left subset_union_right)
    sdiff_subset hB hd' (hsel Z hz hsz hdz sdiff_subset)
    (fun _ h => ⟨h.1,fun hz => h.2 (hwn hz)⟩) P hg
    (fun A hA => hp A _ (hA.trans_lt (lt_min_iff.mp hcost).1) hp')
  exact ⟨A,hA,hA'.trans_lt (lt_min_iff.mp hcost).2,ha⟩

end Primary
end Ensemble
