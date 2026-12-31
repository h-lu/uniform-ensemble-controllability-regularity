module

public import Ens.Growth
public import Ens.InputRank

/-! Both necessity assertions of Theorem C. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {k n m s : ℕ} {α : ℝ} {S : Set (Vec ℝ k)}

theorem state_lower_ℂ (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hk : 2 ≤ k) (hn : 0 < n) {A : C(S,Mat ℂ n n)} {B : C(S,Mat ℂ n m)}
    (hA : Regular S s α A) (hB : Regular S s α B) (hc : Controllable A B) :
    stateThreshold k n m s False := by
  obtain ⟨hk',hm⟩ := state_complex_obstruction hS hi hk hn hc
  subst k
  refine ⟨rfl,?_,False.elim⟩
  rcases Nat.eq_zero_or_pos s with h|h
  · omega
  obtain ⟨U,G,ho,hu,hg,hd⟩ := effective_row hS hi hn h hc
    (smooth_extension hA) (smooth_extension hB)
  exact single_row_lower ho hu hg hd

theorem state_lower_ℝ (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hk : 2 ≤ k) (hn : 0 < n) {A : C(S,Mat ℝ n n)} {B : C(S,Mat ℝ n m)}
    (hA : Regular S s α A) (hB : Regular S s α B) (hc : Controllable A B) :
    stateThreshold k n m s True := by
  obtain ⟨hk',hm,he⟩ := state_real_obstruction hS hi hk hn hc
  subst k
  refine ⟨rfl,?_,fun _ => he⟩
  rcases Nat.eq_zero_or_pos s with h|h
  · omega
  have _ := isCompact_iff_compactSpace.mp hS
  obtain ⟨U,G,ho,hu,hg,hd⟩ := effective_row hS hi hn h ((controllable_cmatrix_iff _ _).mpr hc)
    (smooth_extension_real hA) (smooth_extension_real hB)
  exact single_row_lower ho hu hg hd

theorem necessary_C (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hk : 2 ≤ k) (hn : 0 < n) (m s : ℕ) (α : ℝ) :
    BothFields fun K _ _ isReal =>
      ((∃ (A : C(S,Mat K n n)) (B : C(S,Mat K n m)),
        Regular S s α A ∧ Regular S s α B ∧ Controllable A B) →
        stateThreshold k n m s isReal) ∧
      ∀ B₀ : Mat K n m, (∃ A : C(S,Mat K n n),
        Regular S s α A ∧ Controllable A (ContinuousMap.const S B₀)) →
        stateThreshold k n B₀.rank s isReal := by
  have _ := isCompact_iff_compactSpace.mp hS
  constructor
  · constructor
    · rintro ⟨A,B,ha,hb,hc⟩
      exact state_lower_ℝ hS hi hk hn ha hb hc
    · rintro D ⟨A,ha,hc⟩
      obtain ⟨B,hb⟩ := reduce_constant_input A D hc
      exact state_lower_ℝ hS hi hk hn ha (regular_const S s α B) hb
  · constructor
    · rintro ⟨A,B,ha,hb,hc⟩
      exact state_lower_ℂ hS hi hk hn ha hb hc
    · rintro D ⟨A,ha,hc⟩
      obtain ⟨B,hb⟩ := reduce_constant_input A D hc
      exact state_lower_ℂ hS hi hk hn ha (regular_const S s α B) hb

end Ensemble

