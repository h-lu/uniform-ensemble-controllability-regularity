module

public import Ens.Half

/-! High-frequency derivative data on an interval, with all lower derivatives small. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

variable {G H : ℝ → ℝ → ℂ} {h : ℝ → ℂ}

def osc (t x : ℝ) := Complex.exp ((t:ℂ) * x * Complex.I)

@[simp] theorem osc_norm (t x) : ‖osc t x‖ = 1 := by simp [osc,Complex.norm_exp]

@[fun_prop] theorem osc_cont (t) : Continuous (osc t) := by unfold osc; fun_prop

theorem osc_add (t u x) : osc (t+u) x = osc t x * osc u x := by
  simp [osc,add_mul,Complex.exp_add]

theorem osc_deriv (t x) : HasDerivAt (osc t) (osc t x * (t * Complex.I)) x := by
  simpa [osc] using! (((hasDerivAt_id' x).ofReal_comp.const_mul (t:ℂ)).mul_const Complex.I).cexp

theorem line_poly (hk : IsCompact J) (hc : Continuous h) (he : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ x ∈ J, ‖P.eval (x:ℂ) - h x‖ < ε := by
  obtain ⟨P,hP⟩ := graph_poly hk (continuous_const (y := (0:ℝ)))
    ⟨_,hc.comp continuous_subtype_val⟩ he
  exact ⟨P,fun x hx => hP ⟨x,hx⟩⟩

def trial (P : Polynomial ℂ) (t x : ℝ) :=
  P.eval (x:ℂ) * osc t x / (t * Complex.I)

theorem trial_deriv (P : Polynomial ℂ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (trial P t) (trial (derivative P) t x + P.eval (x:ℂ) * osc t x) x := by
  have hx : HasDerivAt (fun x : ℝ => P.eval (x:ℂ)) ((derivative P).eval (x:ℂ)) x := by
    simpa using! pd_deriv (hasDerivAt_id' x).ofReal_comp P 0
  refine ((hx.mul (osc_deriv t x)).div_const ((t:ℂ) * Complex.I)).congr_deriv ?_
  unfold trial
  rw [add_div,← mul_assoc (P.eval _),mul_div_cancel_right₀ _
    (mul_ne_zero (by exact_mod_cast ht.ne') Complex.I_ne_zero)]

theorem trial_small (hk : IsCompact J) (P : Polynomial ℂ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x ∈ J, ‖trial P t x‖ < ε := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    ((ev_entire P).continuous.comp Complex.continuous_ofReal).continuousOn
  filter_upwards [eventually_gt_atTop (C/ε),eventually_gt_atTop 0] with t ht ht'
  intro x hx
  rw [trial,norm_div,norm_mul,norm_mul,osc_norm,Complex.norm_I,mul_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg ht'.le,div_lt_iff₀ ht',mul_comm]
  exact (hC x hx).trans_lt ((div_lt_iff₀ he).mp ht)

theorem tiny (hk : IsCompact J) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ x ∈ J, δ * ‖x‖ < ε := by
  obtain ⟨C,hC⟩ := hk.isBounded.subset_closedBall 0
  let R := |C|+2
  have hR : 1 < R := by unfold R; linarith [abs_nonneg C]
  have hR' : 0 < R := zero_lt_one.trans hR
  refine ⟨ε/R,by positivity,div_lt_self he hR,fun x hx => ?_⟩
  have hx' := mem_closedBall_zero_iff.mp (hC hx)
  have hxr : ‖x‖ < R := by unfold R; linarith [le_abs_self C]
  exact (mul_lt_mul_of_pos_left hxr (by positivity : 0 < ε/R)).trans_eq (div_mul_cancel₀ _ hR'.ne')

theorem lift_deriv (hv : Convex ℝ J) (h0 : 0 ∈ J) {f g : ℝ → ℂ} (_he : 0 < ε)
    (h : ∀ x ∈ J, ε * ‖x‖ < r) (hf : ∀ x, HasDerivAt f (g x) x)
    (P : Polynomial ℂ) (hp : ∀ x ∈ J, ‖P.eval (x:ℂ) - g x‖ ≤ ε) :
    ∃ Q : Polynomial ℂ, derivative Q = P ∧ ∀ x ∈ J, ‖Q.eval (x:ℂ) - f x‖ < r := by
  obtain ⟨Q,hQ,hQ'⟩ := poly_primitive_data 1 P 0 (fun _ => f 0)
  have hd : derivative Q = P := hQ
  have hz : Q.eval 0 = f 0 := hQ' 0 zero_lt_one
  refine ⟨Q,hd,fun x hx => ?_⟩
  have hl (x : ℝ) : HasDerivAt (fun y : ℝ => Q.eval (y:ℂ) - f y) (P.eval (x:ℂ) - g x) x := by
    have h1 := pd_deriv (hasDerivAt_id' x).ofReal_comp Q 0
    rw [show pd (0+1) Q = P from hQ] at h1
    simpa using! h1.sub (hf x)
  have hb := hv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hl x).hasDerivWithinAt) hp h0 hx
  rw [sub_zero x] at hb
  simpa [hz] using hb.trans_lt (h x hx)


def TopData (J : Set ℝ) (k : ℕ) (G : ℝ → ℝ → ℂ) :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∃ P : Polynomial ℂ,
    (∀ x ∈ J, ‖(pd k P).eval (x:ℂ) - G t x‖ < ε) ∧
    ∀ j < k, ∀ x ∈ J, ‖(pd j P).eval (x:ℂ)‖ < ε

theorem osc_first (hk : IsCompact J) (hv : Convex ℝ J) (h0 : 0 ∈ J) (hc : Continuous h) :
    TopData J 1 (fun t x => h x * osc t x) := by
  intro ε he
  obtain ⟨δ,hd,hd',hδ⟩ := tiny hk (half_pos he)
  obtain ⟨A,hA⟩ := line_poly hk hc (show 0 < δ/3 by positivity)
  filter_upwards [trial_small hk A (half_pos he),
    trial_small hk (derivative A) (by positivity : 0 < δ/3),eventually_gt_atTop 0]
    with t ht ht' hpos
  obtain ⟨P,hP⟩ := line_poly hk (hc.mul (osc_cont t)) (show 0 < δ/3 by positivity)
  have h1 (x) (hx : x ∈ J) :
      ‖P.eval (x:ℂ) - (trial (derivative A) t x + A.eval (x:ℂ) * osc t x)‖ ≤ δ := by
    rw [show P.eval (x:ℂ) - (trial (derivative A) t x + A.eval (x:ℂ) * osc t x) =
      (P.eval (x:ℂ) - h x * osc t x) - (A.eval (x:ℂ) - h x) * osc t x -
        trial (derivative A) t x by ring]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul,osc_norm,mul_one]
    have hp : ‖P.eval (x:ℂ)-h x * osc t x‖ < δ/3 := hP _ hx
    linarith [hA x hx,ht' x hx]
  obtain ⟨Q,hQ,hQ'⟩ := lift_deriv hv h0 hd hδ (trial_deriv A hpos) P h1
  refine ⟨Q,fun x hx => ?_,fun j hj x hx => ?_⟩
  · rw [show pd 1 Q = P from hQ]
    exact (hP _ hx).trans (by linarith)
  · rw [show j = 0 by omega,pd_zero]
    exact (norm_le_norm_sub_add _ _).trans_lt
      ((add_lt_add (hQ' _ hx) (ht _ hx)).trans_eq (add_halves _))

theorem osc_all (hk : IsCompact J) (hv : Convex ℝ J) (h0 : 0 ∈ J) (hc : Continuous h)
    (k : ℕ) : TopData J k (fun t x => h x * osc t x) := by
  induction k with
  | zero =>
    intro ε he
    exact Eventually.of_forall fun t => by
      obtain ⟨P,hP⟩ := line_poly hk (hc.mul (osc_cont t)) he
      exact ⟨P,hP,fun j hj => by omega⟩
  | succ k ih =>
    by_cases hk0 : k = 0
    · rw [hk0]; exact osc_first hk hv h0 hc
    intro ε he
    obtain ⟨δ,hd,hd',hδ⟩ := tiny hk he
    filter_upwards [ih δ hd] with t ht
    obtain ⟨P,hP,hP'⟩ := ht
    obtain ⟨Q,hQ,hQ'⟩ := lift_deriv hv h0 hd hδ
      (fun _ => hasDerivAt_const _ (0:ℂ)) P (fun x hx => by
        rw [sub_zero]; exact (hP' 0 (by omega) x hx).le)
    refine ⟨Q,fun x hx => ?_,fun j hj x hx => ?_⟩
    · rw [pd_der,hQ]; exact (hP _ hx).trans hd'
    cases j with
    | zero => simpa using hQ' x hx
    | succ j => rw [pd_der,hQ]; exact (hP' j (by omega) x hx).trans hd'

end Trunc
end Ensemble

