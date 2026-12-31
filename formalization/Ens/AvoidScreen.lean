module

public import Ens.Forbidden
public import Ens.Reserved

/-! Uniform avoidance of a normalized compact screen over the plane or real axis. -/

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

def Slim (D : C(X,Square n)) (Γ) (m) := ∀ᶠ z in residual ℂ, width D Γ z < m

theorem avoid_screen (h : Setting D Γ ρ L m) (hs : Slim D Γ m) (hz : IsCompact Z)
    (B : Tuple X n m) (g : C(X,V n)) (M) (he : 0 < ε) :
    ∃ f : C(ℂ,Scalars m), ∀ z ∈ disc D, ‖f z‖ < ε ∧ f z ∉ forbidden D Γ Z M g B z := by
  let Y z := forbidden D Γ Z M g B z
  let P z := ball (0 : Scalars m) ε ∩ (Y z)ᶜ
  have hc := forbidden_closed D h.compact hz M g B
  have ho : Selection.Open P := (isOpen_ball.preimage continuous_snd).inter hc.isOpen_compl
  have hy (z) : IsClosed (Y z) := hc.preimage (continuous_const.prodMk continuous_id)
  have hd (z) : ThinBy 1 (Y z) := forbidden_thin h.size h.inputs
  have hn (z) : (P z).Nonempty := by
    obtain ⟨a,ha,hd'⟩ := (hd z).dense.exists_dist_lt 0 he
    exact ⟨a,mem_ball.mpr (by rwa [dist_comm]),ha⟩
  have ht (z) : Stable False (P z) := fun a ha c hc => by
    rw [hc.2 id,one_smul]; exact ha
  have hp (z) : ∀ a ∈ P z, ∀ b ∈ P z, Connects False (P z) a b := by
    intro a ha b hb
    obtain ⟨γ,h₁,h₂,hγ⟩ := ((hd z).canMove fits_I).path_ball (hy z) he ha hb
    exact ⟨1,γ,allowed_one _,h₁,by rw [one_smul]; exact h₂,hγ⟩
  have hfill : ∀ᶠ z in residual ℂ, Fillable False (P z) := by
    refine hs.mono fun z hz => CanMove.fills ?_ (hy z) he 0
    rcases (Y z).eq_empty_or_nonempty with h0|h0
    · rw [h0,compl_empty]
      exact canMove_univ
    exact (forbidden_strict h.size hz h0).canMove fits_box
  have H : Scheme False P P P :=
    ⟨ho,ho,ho,fun _ => Subset.rfl,fun _ => Subset.rfl,hn,ht,ht,hp,hp,dense_lines hfill⟩
  obtain ⟨f,hf⟩ := H.global _ (norm_nonneg (act D))
  exact ⟨f,fun z hz => ⟨mem_ball_zero_iff.mp (hf z hz).1,(hf z hz).2⟩⟩

theorem avoid_axis (h : Setting D Γ ρ L m) (hs : ∀ z, width D Γ z < m)
    (B : Tuple X n m) (g : C(X,V n)) (M) (he : 0 < ε) :
    ∃ f : C(ℂ,Scalars m), ∀ z ∈ axisPart ρ D,
      ‖f z‖ < ε ∧ f z ∉ forbidden D Γ (axisPart ρ D) M g B z ∧ star (f z) = f z := by
  let Y (x : ℝ) := (embed m) ⁻¹' forbidden D Γ (axisPart ρ D) M g B x
  let P x a := a ∈ ball (0 : RScalars m) ε ∩ (Y x)ᶜ
  have hc := forbidden_closed D h.compact (axis_compact ρ D) M g B
  have hE := (embed m).continuous_of_finiteDimensional
  have ho : OpenGraph P := (isOpen_ball.preimage continuous_snd).inter
    (hc.isOpen_compl.preimage ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (hE.comp continuous_snd)))
  have hy (x) : IsClosed (Y x) := hc.preimage (continuous_const.prodMk hE)
  have hm (x) : CanMove unitInterval (Y x)ᶜ := by
    rcases (Y x).eq_empty_or_nonempty with h0|h0
    · rw [h0,compl_empty]
      exact canMove_univ
    exact (real_thin h.size (hs x) h0).canMove fits_I
  have hn (x) : ∃ a, P x a := by
    obtain ⟨f,hf⟩ := hm x (ContinuousMap.const _ 0) ε he
    exact ⟨f 0,mem_ball.mpr (hf 0).2,(hf 0).1⟩
  have hl (x) : Link P P x := by
    intro a b ha hb
    obtain ⟨γ,h₀,h₁,hγ⟩ := (hm x).path_ball (hy x) he ha hb
    exact ⟨γ,h₀,fun s hs => by rwa [h₁],hγ⟩
  obtain ⟨u,hu⟩ := hn (-‖act D‖)
  obtain ⟨f,_,hf⟩ := line (neg_le_self (norm_nonneg (act D))) ho ho (fun _ _ => id)
    dense_univ (fun x _ _ => hl x) (fun x _ => hn x) hu
  let F := fun z : ℂ => embed m (f z.re)
  refine ⟨⟨F,hE.comp (f.continuous.comp Complex.continuous_re)⟩,fun z hz => ?_⟩
  have hh := hf z.re (abs_le.mp ((Complex.abs_re_le_norm z).trans
    (mem_closedBall_zero_iff.mp hz.1)))
  have e : (z.re : ℂ) = z := Complex.ext rfl hz.2.2.symm
  refine ⟨by change ‖embed m _‖ < _; rw [embed_norm]; exact mem_ball_zero_iff.mp hh.1,
    ?_,star_embed _⟩
  have hn : F z ∉ forbidden D Γ (axisPart ρ D) M g B z.re := hh.2
  rwa [e] at hn

end Primary
end Ensemble

