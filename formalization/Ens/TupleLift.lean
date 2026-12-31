module

public import Ens.Choices

/-! Lifting small continuous families of columns. Averaging preserves all conjugate conditions. -/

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

variable {Ω : Set (X × ℂ)}

theorem Active.lift_tuple (h : Active D Γ Λ Ω L M) (he : 0 < ε)
    {v : X × ℂ → Block n m} (hc : Continuous v)
    (hΓ : ∀ x z, (x,z) ∈ Γ → ∀ i, ‖v (x,z) i‖ < ε)
    (hΛ : ∀ x z, (x,z) ∈ Λ → ∀ i, v (x,z) i ∈ lost (op (D x)) z L) :
    ∃ A : Tuple X n m, ‖A‖ ≤ cost n M * ε ∧ ∀ x z, (x,z) ∈ Ω →
      ∀ i, A i x ≡ v (x,z) i [SMOD lost (op (D x)) z L] := by
  choose g hg hh using fun i => h.lift ((continuous_apply i).comp hc) he
    (fun x z hz => near_of_lt (hΓ x z hz i)) (fun x z hz => hΛ x z hz i)
  exact ⟨g,(pi_norm_le_iff_of_nonneg (mul_nonneg h.pos.le he.le)).mpr hg,fun x z hz i => hh i x z hz⟩

def symmPart {E : Type*} [AddCommGroup E] [Module ℝ E] [Star E] (ρ : Prop) (a : E) :=
  if ρ then (1/2:ℝ) • a + (1/2:ℝ) • star a else a

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StarAddMonoid E]
  [NormedStarGroup E] [StarModule ℝ E] {p q : E}

omit [NormedStarGroup E] in
theorem symmPart_fixed (ρ) (p : E) : Fixed ρ _ (symmPart ρ p) := by
  intro hr
  simp [symmPart,hr,star_smul,add_comm]

omit [NormedStarGroup E] [StarModule ℝ E] in
theorem symmPart_mem {S : Set E} (h : Convex ℝ S) (hp : p ∈ S) (hs : ρ → star p ∈ S) :
    symmPart ρ p ∈ S := by
  unfold symmPart
  split
  · exact h hp (hs ‹_›) (by norm_num) (by norm_num) (by norm_num)
  · exact hp

omit [StarModule ℝ E] in
theorem symmPart_norm (ρ : Prop) (p : E) : ‖symmPart ρ p‖ ≤ ‖p‖ :=
  mem_closedBall_zero_iff.mp (symmPart_mem (convex_closedBall (0:E) ‖p‖)
    (mem_closedBall_zero_iff.mpr le_rfl) (fun _ => mem_closedBall_zero_iff.mpr (norm_star _).le))

omit [StarModule ℝ E] in
theorem symmPart_dist (hq : Fixed ρ _ q) (p : E) : dist (symmPart ρ p) q ≤ dist p q :=
  mem_closedBall.mp (symmPart_mem (convex_closedBall q (dist p q))
    (mem_closedBall.mpr le_rfl) (fun hr => mem_closedBall.mpr (by rw [← hq hr,dist_star_star,hq hr])))

end

omit [CompactSpace X] in
theorem symmPart_tuple (hs : SymGraph ρ Γ) (hd : RealDrift ρ D) {v : X × ℂ → Block n m}
    (hv : ρ → ∀ x z, (x,z) ∈ Γ → v (x,conj z) = star (v (x,z)))
    (h : ∀ x z, (x,z) ∈ Γ → ∀ i, B i x ≡ v (x,z) i [SMOD lost (op (D x)) z L])
    (x z) (hz : (x,z) ∈ Γ) (i) :
    symmPart ρ B i x ≡ v (x,z) i [SMOD lost (op (D x)) z L] := by
  have ht : ρ → star (B i x) ≡ v (x,z) i [SMOD lost (op (D x)) z L] := by
    intro hr
    have hh := star_mod (hd hr x) (h x _ (hs hr _ _ hz) i)
    simpa only [hv hr x z hz,Pi.star_apply,star_star,starRingEnd_self_apply] using hh
  unfold symmPart
  split
  · exact convex_mod _ _ (h x z hz i) (ht ‹_›) (a := (1/2:ℝ)) (b := (1/2:ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  · exact h x z hz i

theorem Active.fixed_lift (h : Active D Γ Λ Ω L M) (hs : SymGraph ρ Ω) (hd : RealDrift ρ D)
    (he : 0 < ε) {v : X × ℂ → Block n m} (hc : Continuous v)
    (hv : ρ → ∀ x z, (x,z) ∈ Ω → v (x,conj z) = star (v (x,z)))
    (hΓ : ∀ x z, (x,z) ∈ Γ → ∀ i, ‖v (x,z) i‖ < ε)
    (hΛ : ∀ x z, (x,z) ∈ Λ → ∀ i, v (x,z) i ∈ lost (op (D x)) z L) :
    ∃ A : Tuple X n m, Fixed ρ _ A ∧ ‖A‖ ≤ cost n M * ε ∧ ∀ x z, (x,z) ∈ Ω →
      ∀ i, A i x ≡ v (x,z) i [SMOD lost (op (D x)) z L] := by
  obtain ⟨A,hA,hv'⟩ := h.lift_tuple he hc hΓ hΛ
  exact ⟨_,symmPart_fixed ρ A,(symmPart_norm _ A).trans hA,symmPart_tuple hs hd hv hv'⟩

end Primary
end Ensemble
