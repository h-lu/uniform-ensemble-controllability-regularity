module

public import Ens.Row
public import Mathlib.LinearAlgebra.Lagrange

/-! Uniform polynomial selectors on separated spectral pieces in §10. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

def selector (i j : Fin n) : ℂ := if i = j then 1 else 0

def Separated (z : Fin n → X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ i, ∃ P : Polynomial ℂ, ∀ j x, ‖P.eval (z j x) - selector i j‖ < ε

def sharpen (P : Polynomial ℂ) := P^2 * (3 - 2*P)

theorem sharpen_zero {x : ℂ} (hx : ‖x‖ ≤ 1/8) :
    ‖x^2 * (3-2*x)‖ ≤ 1/2 * ‖x‖ := by
  have h : ‖(3:ℂ)-2*x‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    linarith
  rw [norm_mul,norm_pow,sq,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hx h (norm_nonneg _) (by norm_num))
    (norm_nonneg x)).trans_eq ?_
  ring

theorem sharpen_step {x : ℂ} {i j : Fin n} (hx : ‖x - selector i j‖ ≤ 1/8) :
    ‖x^2 * (3-2*x) - selector i j‖ ≤ 1/2 * ‖x - selector i j‖ := by
  unfold selector at *
  split_ifs at hx ⊢
  · rw [show x^2*(3-2*x)-1 = -((1-x)^2 * (3-2*(1-x))) by ring,norm_neg,norm_sub_rev x]
    apply sharpen_zero
    rwa [norm_sub_rev]
  · simp only [sub_zero] at hx ⊢
    exact sharpen_zero hx

theorem sharpen_iter {P : Polynomial ℂ} {x : ℂ} {i j : Fin n}
    (hx : ‖P.eval x - selector i j‖ ≤ 1/8) (k : ℕ) :
    ‖(sharpen^[k] P).eval x - selector i j‖ ≤ (1/2:ℝ)^k * (1/8) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Function.iterate_succ_apply',pow_succ' (1/2:ℝ) k,mul_assoc,sharpen]
    simp only [eval_mul,eval_pow,eval_sub,eval_ofNat]
    exact (sharpen_step (ih.trans (mul_le_of_le_one_left (by norm_num) h))).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

omit [MetricSpace X] in
theorem Separated.injective {z : Fin n → X → ℂ} (hz : Separated z) (x : X) :
    Function.Injective (fun i => z i x) := by
  intro i j h
  by_contra hne
  obtain ⟨P,hP⟩ := hz (1/2) (by norm_num) i
  have hi := hP i x
  have hj := hP j x
  change z i x = z j x at h
  simp [selector,h,hne] at hi hj
  linarith [norm_le_norm_sub_add (1:ℂ) (P.eval (z j x)),norm_one (α := ℂ),
    norm_sub_rev (1:ℂ) (P.eval (z j x))]

omit [MetricSpace X] in
theorem near_centers {c : Fin n → ℂ} (hc : Function.Injective c) (hl : ∀ i, (c i).re < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Fin n → X → ℂ, (∀ i x, dist (z i x) (c i) < δ) →
      Separated z ∧ ∀ i x, (z i x).re < 0 := by
  let P := Lagrange.basis Finset.univ c
  have he (i j) : (P i).eval (c j) = selector i j := by
    by_cases h : i = j
    · subst j
      simpa [selector,P] using Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i)
    · simp [selector,P,h]
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ∀ w ∈ ball (c j) δ, w.re < 0 ∧
      ∀ i, ‖(P i).eval w - selector i j‖ < 1/8 := by
    apply eventually_all.mpr
    intro j
    have hu : ∀ᶠ w in 𝓝 (c j), w.re < 0 ∧ ∀ i, ‖(P i).eval w - selector i j‖ < 1/8 := by
      refine (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (hl j))).and
        (eventually_all.mpr fun i => ?_)
      have h := (ev_entire (P i)).continuous.continuousAt (x := c j)
      exact (h.sub_const (selector i j)).norm.eventually (gt_mem_nhds (by
        change ‖(P i).eval (c j) - selector i j‖ < (1:ℝ)/8
        rw [he,sub_self,norm_zero]; norm_num))
    obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hu
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with δ hδ
    exact fun w hw => hh (lt_trans (mem_ball.mp hw) hδ)
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and ht).exists
  refine ⟨δ,hδ,fun z hz => ⟨?_,fun i x => (h i _ (hz i x)).1⟩⟩
  intro ε hε i
  have he' := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const (1/8)
  rw [zero_mul] at he'
  obtain ⟨k,hk⟩ := (he'.eventually (gt_mem_nhds hε)).exists
  exact ⟨sharpen^[k] (P i),fun j x => (sharpen_iter (h j _ (hz j x) |>.2 i).le k).trans_lt hk⟩

end Ensemble

