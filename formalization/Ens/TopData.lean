module

public import Ens.Oscillate

/-! Cancellation by one real oscillation and one complex scalar at the requested order. -/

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

theorem TopData.add (hg : TopData J k G) (hh : TopData J k H) :
    TopData J k (fun t x => G t x + H t x) := by
  intro ε he
  filter_upwards [hg _ (half_pos he),hh _ (half_pos he)] with t ht hu
  obtain ⟨P,hP,hP'⟩ := ht
  obtain ⟨Q,hQ,hQ'⟩ := hu
  refine ⟨P+Q,fun x hx => ?_,fun j hj x hx => ?_⟩
  · rw [pd_add,eval_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (hP x hx) (hQ x hx)).trans_eq (add_halves _))
  · rw [pd_add,eval_add]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add (hP' j hj x hx) (hQ' j hj x hx)).trans_eq (add_halves _))

theorem TopData.dbl (hg : TopData J k G) : TopData J k (fun t x => G (t+t) x) :=
  fun ε he => (show Tendsto (fun t : ℝ => t+t) atTop atTop from
    tendsto_atTop.2 fun r => (eventually_ge_atTop (r/2)).mono fun _ hh => by linarith).eventually (hg _ he)

def pulse (t d x : ℝ) (a : ℂ) :=
  (d:ℂ) * (a * conj (osc t x) + conj (a * conj (osc t x)))

def scalar (t d x : ℝ) := (d:ℂ)⁻¹ * osc t x

@[simp] theorem star_pulse (t d x a) : conj (pulse t d x a) = pulse t d x a := by
  simp only [pulse,map_mul,map_add,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem pulse_le (t d x a) : ‖pulse t d x a‖ ≤ |d| *(‖a‖+‖a‖) := by
  rw [pulse,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by simp))
    (abs_nonneg _)

theorem pulse_id (t d x : ℝ) (hd : d ≠ 0) (a b : ℂ) :
    a - (b + pulse t d x a) * scalar t d x =
      (-b * (d:ℂ)⁻¹) * osc t x + (-conj a) * osc (t+t) x := by
  have h : conj (osc t x) * osc t x = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,osc_norm]; simp
  unfold pulse scalar
  rw [osc_add,map_mul,starRingEnd_self_apply]
  have h' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp
  linear_combination -d * a * h

theorem norm_div_fact (a : ℂ) (j : ℕ) : ‖a / j.factorial‖ ≤ ‖a‖ := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos j)

theorem TopData.jet_bound (i : Fin L)
    (hg : TopData J i.val (fun t x => G t x * i.val.factorial)) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ P : Polynomial ℂ,
      (∀ x ∈ J, ‖jet L P x i - G t x‖ < ε) ∧
      ∀ j : Fin L, j < i → ∀ x ∈ J, ‖jet L P x j‖ < ε := by
  filter_upwards [hg _ he] with t ht
  obtain ⟨P,hP,hP'⟩ := ht
  refine ⟨P,fun x hx => ?_,fun j hj x hx => ?_⟩
  · rw [jet_pd,div_sub' (by exact_mod_cast Nat.factorial_ne_zero i.val),mul_comm _ (G t x)]
    exact (norm_div_fact _ _).trans_lt (hP _ hx)
  · rw [jet_pd]
    exact (norm_div_fact _ _).trans_lt (hP' _ hj x hx)

theorem oscillatory_cancel (hk : IsCompact J) (hv : Convex ℝ J) (h0 : 0 ∈ J)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {d : ℝ} (hd : d ≠ 0)
    (i : Fin L) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ P : Polynomial ℂ,
      (∀ x ∈ J, ‖jet L P x i + (g x + pulse t d x (f x)) * scalar t d x - f x‖ < ε) ∧
      ∀ j : Fin L, j < i → ∀ x ∈ J, ‖jet L P x j‖ < ε := by
  let G t x := f x - (g x + pulse t d x (f x)) * scalar t d x
  have hG : TopData J i.val (fun t x => G t x * i.val.factorial) := by
    have ha := osc_all hk hv h0
      ((hg.neg.mul continuous_const (g := fun _ => (d:ℂ)⁻¹)).mul
        (continuous_const (y := (i.val.factorial:ℂ)))) i.val
    have hb := osc_all hk hv h0
      ((continuous_star.comp hf).neg.mul (continuous_const (y := (i.val.factorial:ℂ)))) i.val
    convert ha.add hb.dbl using 1
    funext t x
    simp only [G,pulse_id t d x hd,Pi.mul_apply,Pi.neg_apply,Function.comp_apply]
    change _ = -g x * _ * _ * _ + -conj (f x) * _ * _
    ring
  filter_upwards [TopData.jet_bound (G := G) i hG he] with t ht
  obtain ⟨P,hP,hP'⟩ := ht
  refine ⟨P,fun x hx => ?_,hP'⟩
  rw [← sub_sub_eq_add_sub]
  exact hP _ hx

end Trunc
end Ensemble

