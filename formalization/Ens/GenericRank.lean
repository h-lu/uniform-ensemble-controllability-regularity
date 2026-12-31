module

public import Ens.AllScreens

/-! Residual simultaneous rank in the free or axis-preserving family. -/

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

theorem can_off_axis (h : Setting D Γ ρ L m) (hs : Slim D Γ m)
    (hF : IsClosed F) (hsF : SymSet ρ F) (hz : IsCompact Z) (hZ : Z ⊆ disc D)
    (hd : Disjoint F Z) (hu : ρ → ∀ z ∈ Z, 0 < z.im) : CanChange D Γ ρ L F Z m := by
  intro g hg M _ B hB ε he
  apply change_screen h hz hF hsF hd hB hg he
  intro δ hδ
  obtain ⟨f,hf⟩ := avoid_screen h hs hz B g M hδ
  refine ⟨f,fun z hz => hf z (hZ hz),fun hr z hz hc => ?_⟩
  have := hu hr _ hc
  rw [Complex.conj_im] at this
  exact (not_lt_of_ge (neg_nonpos.mpr (hu hr _ hz).le) this).elim

theorem can_on_axis (h : Setting D Γ ρ L m) (hs : ∀ z, width D Γ z < m) :
    CanChange D Γ ρ L ∅ (axisPart ρ D) m := by
  intro g hg M _ B hB ε he
  apply change_screen h (axis_compact ρ D) isClosed_empty (fun _ _ h => h.elim)
    (by simp) hB hg he
  intro δ hδ
  obtain ⟨f,hf⟩ := avoid_axis h hs B g M hδ
  refine ⟨f,fun z hz => ⟨(hf z hz).1,(hf z hz).2.1⟩,fun _ z hz _ => ?_⟩
  have e : conj z = z := Complex.ext rfl (by rw [Complex.conj_im,hz.2.2,neg_zero])
  rw [e,(hf z hz).2.2]

theorem RankAt.outside (h : Γ ⊆ graph D) (hz : z ∉ disc D) (B : Tuple X n m) :
    RankAt D Γ z B := by
  intro ℓ hℓ _
  ext f
  exact hℓ f fun x hx => (hz (in_disc (h hx))).elim

theorem generic_rank (h : Setting D Γ ρ L m) (hs : Slim D Γ m)
    (hf : F ⊆ axisPart ρ D) (hc : IsClosed F) (hsF : SymSet ρ F)
    (ha : ∀ᶠ B : Fam D Γ ρ L F B₀ in residual _, ∀ z ∈ axisPart ρ D, RankAt D Γ z B.val) :
    ∀ᶠ B : Fam D Γ ρ L F B₀ in residual _, ∀ z, RankAt D Γ z B.val := by
  let S (j : ℕ) := {z ∈ disc D | ¬ρ ∨ 1/((j:ℝ)+1) ≤ z.im}
  have hk (j) : IsCompact (S j) := (disc_compact D).inter_right
    (isClosed_const.union (isClosed_le continuous_const Complex.continuous_im))
  have hup (j) (hr : ρ) (z) (hz : z ∈ S j) : 0 < z.im :=
    (show 0 < 1/((j:ℝ)+1) by positivity).trans_le (hz.2.resolve_left (not_not.mpr hr))
  have hd (j) : Disjoint F (S j) := disjoint_left.mpr fun z hz h' =>
    (hup j (hf hz).2.1 z h').ne' (hf hz).2.2
  have hr : ∀ᶠ B : Fam D Γ ρ L F B₀ in residual _, ∀ j z, z ∈ S j → RankAt D Γ z B.val :=
    eventually_countable_forall.mpr fun j =>
      (can_off_axis h hs hc hsF (hk j) (fun _ h => h.1) (hd j) (hup j)).ranks
        h.compact (hk j) B₀
  filter_upwards [ha,hr] with B ha hr
  intro z
  by_cases hz : z ∈ disc D
  · by_cases hρ : ρ
    · rcases lt_trichotomy 0 z.im with h₁|h₁|h₁
      · obtain ⟨j,hj⟩ := exists_nat_one_div_lt h₁
        exact hr j z ⟨hz,Or.inr hj.le⟩
      · exact ha z ⟨hz,hρ,h₁.symm⟩
      · obtain ⟨j,hj⟩ := exists_nat_one_div_lt (neg_pos.mpr h₁)
        exact RankAt.reflect h hρ B.property.1 (hr j (conj z)
          ⟨disc_sym D ρ hρ z hz,Or.inr (by rw [Complex.conj_im]; exact hj.le)⟩)
    · exact hr 0 z ⟨hz,Or.inl hρ⟩
  exact RankAt.outside h.sub hz _

theorem strict_rank (h : Setting D Γ ρ L m) (hs : ∀ z, width D Γ z < m) (B₀ : Tuple X n m) :
    Dense {B : Fam D Γ ρ L ∅ B₀ | ∀ z, RankAt D Γ z B.val} :=
  dense_of_mem_residual (generic_rank h (Eventually.of_forall hs) (empty_subset _) isClosed_empty
    (fun _ _ h => h.elim) ((can_on_axis h hs).ranks h.compact (axis_compact ρ D) B₀))

theorem critical_rank (h : Setting D (graph D) ρ 1 m) (ht : ThinTest D m)
    (hB : ∀ z ∈ axisPart ρ D, RankAt D (graph D) z B₀) :
    Dense {B : Fam D (graph D) ρ 1 (axisPart ρ D) B₀ | ∀ z, RankAt D (graph D) z B.val} :=
  dense_of_mem_residual (generic_rank h (strict_residual ht h.inputs h.size) Subset.rfl
    (axis_compact ρ D).isClosed (axis_sym ρ D) (Eventually.of_forall fun B z hz =>
      (hB z hz).preserve h.positive B.property.2 hz))

end Primary
end Ensemble

