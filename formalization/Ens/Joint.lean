module

public import Ens.Near

/-! Joint lifting and approximation by sections zero on an open spectral neighborhood. -/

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

def OnGraph (D : C(X,Square n)) (Γ : Set (X × ℂ)) (L : ℕ) (f : C(X,V n)) :=
  ∀ x z, (x,z) ∈ Γ → f x ∈ lost (op (D x)) z L

def Vanish (D : C(X,Square n)) (Γ : Set (X × ℂ)) (L : ℕ) (f : C(X,V n)) :=
  ∃ W : Set (X × ℂ), IsOpen W ∧ Γ ⊆ W ∧ OnGraph D (graph D ∩ W) L f

variable [CompactSpace X]

theorem joint_local (hg : Γ ⊆ graph D) (hk : IsCompact Γ)
    (h : Enough (op (D x)) L) (f : C(X,V n))
    (ha : ∃ b, ‖b-f x‖ < ε ∧ ∀ z, (x,z) ∈ Γ → b ∈ lost (op (D x)) z L) :
    ∃ (g : C(X,V n)) (U : Set X) (W : Set (X × ℂ)), IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ Γ ⊆ W ∧
    ∀ y ∈ U, ‖g y - f y‖ < ε ∧ ∀ z, (y,z) ∈ graph D ∩ W → g y ∈ lost (op (D y)) z L := by
  obtain ⟨b,hb,hb'⟩ := ha
  obtain ⟨g,he,S,hs,hx,hg'⟩ := extend_joint hg h hb'
  let R := {y | ∀ z, (y,z) ∈ Γ → z ∈ S} ∩ {y | ‖g y - f y‖ < ε}
  have hr : IsOpen R :=
    (above_open (P := fun p => p.2 ∈ S) hk (hs.preimage continuous_snd)).inter
      (isOpen_lt (g.continuous.sub f.continuous).norm continuous_const)
  obtain ⟨U,hu,hU,hc⟩ := normal_exists_closure_subset (s := {x}) isClosed_singleton hr
    (singleton_subset_iff.mpr ⟨hx,by simpa [he] using hb⟩)
  let W := Prod.fst ⁻¹' (closure U)ᶜ ∪ Prod.snd ⁻¹' S
  refine ⟨g,U,W,hu,hU (mem_singleton _),
    (isClosed_closure.isOpen_compl.preimage continuous_fst).union (hs.preimage continuous_snd),?_,?_⟩
  · rintro ⟨y,z⟩ hy
    by_cases hy' : y ∈ closure U
    · exact Or.inr ((hc hy').1 z hy)
    exact Or.inl hy'
  intro y hy
  exact ⟨(hc (subset_closure hy)).2,fun z hz =>
    hg' _ _ hz.1 (hz.2.resolve_left (fun hn => hn (subset_closure hy)))⟩

theorem joint_approx (hg : Γ ⊆ graph D) (hk : IsCompact Γ)
    (h : ∀ x, Enough (op (D x)) L) {f : C(X,V n)} (he : 0 < ε)
    (ha : ∀ x, ∃ b, ‖b-f x‖ < ε ∧ ∀ z, (x,z) ∈ Γ → b ∈ lost (op (D x)) z L) :
    ∃ g : C(X,V n), ‖g - f‖ < ε ∧ Vanish D Γ L g := by
  choose g U W hu hx hw hs hh using fun x => joint_local hg hk (h x) f (ha x)
  obtain ⟨s,hsub⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let R := ⋂ x ∈ s, W x
  let A (y : X) := ball (f y) ε ∩
    {b : V n | ∀ z, (y,z) ∈ graph D ∩ R → b ∈ lost (op (D y)) z L}
  have hc (y : X) : Convex ℝ (A y) := by
    apply (convex_ball _ _).inter
    intro a ha b hb c d _ _ _ z hz
    exact Submodule.add_mem _ (Submodule.smul_of_tower_mem _ c (ha z hz))
      (Submodule.smul_of_tower_mem _ d (hb z hz))
  obtain ⟨g',hg'⟩ := exists_continuous_forall_mem_convex_of_local hc (fun y => by
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hsub (mem_univ y))
    refine ⟨U x,(hu x).mem_nhds hy,g x,(g x).continuous.continuousOn,fun u h => ?_⟩
    exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact (hh x u h).1),fun z hz =>
      (hh x u h).2 z ⟨hz.1,mem_iInter₂.mp hz.2 x hx⟩⟩)
  refine ⟨g',(ContinuousMap.norm_lt_iff _ he).mpr (fun y => ?_),R,
    isOpen_biInter_finset fun i _ => hw i,subset_iInter₂ (fun i _ => hs i),
    fun x z hz => (hg' x).2 z hz⟩
  simpa only [ContinuousMap.sub_apply,dist_eq_norm] using mem_ball.mp (hg' y).1

theorem vanish_approx (hg : Γ ⊆ graph D) (hk : IsCompact Γ)
    (h : ∀ x, Enough (op (D x)) L) {f : C(X,V n)} (he : 0 < ε)
    (hf : OnGraph D Γ L f) : ∃ g : C(X,V n), ‖g - f‖ < ε ∧ Vanish D Γ L g :=
  joint_approx hg hk h he (fun x => ⟨f x,by simpa using he,hf x⟩)

end Primary
end Ensemble
