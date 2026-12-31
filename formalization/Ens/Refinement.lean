module

public import Ens.Bands

/-! Approximate the highest derivative with a velocity-weighted error on each new graph. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

namespace Curves

def nextLine (n : ℕ) (φ : ℝ → ℝ) := line (wiggle n φ)
def follows (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) := line φ (clock n x)
def slope (P : Polynomial ℂ) (L : ℕ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  (pd L P).eval (follows n φ x) * velocity φ (clock n x)

theorem follows_der (hc : ContDiff ℝ 1 φ) (n x) :
    HasDerivAt (follows n φ) ((speed n x : ℂ) * velocity φ (clock n x)) x := by
  have hh := (line_deriv hc (clock n x)).scomp x (clock_deriv n x)
  rw [Complex.real_smul] at hh
  exact hh

theorem follows_limit (hc : Continuous φ) (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) :
    Tendsto (fun i => follows (N i) φ (u i)) F (𝓝 (line φ x)) :=
  (line_cont hc).continuousAt.tendsto.comp (clock_lim hn hu)

theorem next_limit (hc : Continuous φ) (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) :
    Tendsto (fun i => nextLine (N i) φ (u i)) F (𝓝 (line φ x)) :=
  line_lim (ψ := fun i => wiggle (N i) φ) hu (wiggle_lim hc hn hu)

theorem slope_cont (hc : ContDiff ℝ 1 φ) (P L n) : Continuous (slope P L φ n) := by
  have ht : Continuous (clock n) := by unfold clock phase; fun_prop
  exact ((ev_entire _).continuous.comp ((line_cont hc.continuous).comp ht)).mul
    ((velocity_cont hc).comp ht)

theorem slope_limit (hc : ContDiff ℝ 1 φ) (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x))
    (P L) : Tendsto (fun i => slope P L φ (N i) (u i)) F
      (𝓝 ((pd L P).eval (line φ x) * velocity φ x)) :=
  (((ev_entire _).continuous.continuousAt.tendsto.comp (follows_limit hc.continuous hn hu))).mul
    ((velocity_cont hc).continuousAt.tendsto.comp (clock_lim hn hu))

structure Refinement (J : Set ℝ) (φ : ℝ → ℝ) (P : Polynomial ℂ) (L : ℕ)
    (Q : ℕ → Polynomial ℂ) : Prop where
  initial : ∀ n j, j < L → (pd j (Q n)).eval (line φ 0) = (pd j P).eval (line φ 0)
  top : ∀ n x, x ∈ J →
    ‖(pd L (Q n)).eval (nextLine n φ x) * velocity (wiggle n φ) x -
      slope P L φ n x * (speed n x : ℂ)‖ ≤ 1 / scale n

theorem refine_graph (hJ : IsCompact J) (hc : ContDiff ℝ 1 φ) (P L) :
    ∃ Q, Refinement J φ P L Q := by
  have h (n) : ∃ R : Polynomial ℂ, ∀ x ∈ J,
      ‖R.eval (nextLine n φ x) * velocity (wiggle n φ) x -
        slope P L φ n x * (speed n x : ℂ)‖ ≤ 1 / scale n := by
    let v := velocity (wiggle n φ)
    have hv := velocity_cont (wiggle_smooth hc n)
    obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn hv.continuousOn
    let g (x) := slope P L φ n x * (speed n x : ℂ) / v x
    have hg : Continuous g := ((slope_cont hc P L n).mul (by unfold speed phase; fun_prop)).div
      hv (fun x => velocity_ne _ _)
    have hn := scale_pos n
    obtain ⟨R,hR⟩ := graph_poly hJ (wiggle_smooth hc n).continuous
      ⟨J.domRestrict g,hg.comp continuous_subtype_val⟩
      (show 0 < 1 / scale n / (|C|+1) by positivity)
    refine ⟨R,fun x hx => ?_⟩
    have he : g x * v x = slope P L φ n x * (speed n x : ℂ) :=
      div_mul_cancel₀ _ (velocity_ne _ _)
    rw [← he,show velocity (wiggle n φ) x = v x from rfl,← sub_mul,norm_mul]
    refine (mul_le_mul (hR ⟨x,hx⟩).le ((hC x hx).trans (by linarith [le_abs_self C]))
      (norm_nonneg (v x)) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  choose R hR using h
  choose Q hQ h0 using fun n => poly_primitive_data L (R n)
    (line φ 0) (fun j => (pd j P).eval (line φ 0))
  exact ⟨Q,h0,fun n x hx => by rw [hQ]; exact hR n x hx⟩


variable {Q : ℕ → Polynomial ℂ}

def flowErr (P : Polynomial ℂ) (L : ℕ) (φ : ℝ → ℝ) (Q : ℕ → Polynomial ℂ) (n : ℕ) (x : ℝ) :=
  (pd L (Q n)).eval (nextLine n φ x) * velocity (wiggle n φ) x -
    slope P L φ n x * (speed n x : ℂ)

theorem Refinement.error (h : Refinement J φ P L Q)
    (hn : Tendsto N F atTop) (hm : ∀ᶠ i in F, u i ∈ J) :
    Tendsto (fun i => flowErr P L φ Q (N i) (u i)) F (𝓝 0) :=
  squeeze_zero_norm' (hm.mono fun _ hi => h.top _ _ hi) (scale_lim hn)

theorem Refinement.high (h : Refinement J φ P L Q) (hc : ContDiff ℝ 1 φ)
    (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) (hm : ∀ᶠ i in F, u i ∈ J) :
    Tendsto (fun i => (pd L (Q (N i))).eval (nextLine (N i) φ (u i))) F (𝓝 0) := by
  have hz := lim_mul_bounded (h.error hn hm)
    (G := fun i => (velocity (wiggle (N i) φ) (u i))⁻¹)
    (C := 1) (Eventually.of_forall fun i => by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (velocity_ge _ _))
  have hs := (slope_limit hc hn hu P L).mul (slow_lim hc hn hu)
  rw [mul_zero] at hs
  have hf := hz.add hs
  rw [add_zero] at hf
  refine hf.congr (fun i => ?_)
  rw [flowErr,sub_mul,mul_inv_cancel_right₀ (velocity_ne _ _),div_eq_mul_inv,mul_assoc
    (slope _ _ _ _ _),sub_add_cancel]

def kernelPow (k : ℕ) (w z : ℂ) := (w-z)^k/(k.factorial:ℂ)

def moveDiff (P : Polynomial ℂ) (L k : ℕ) (φ : ℝ → ℝ) (Q : ℕ → Polynomial ℂ)
    (n : ℕ) (w : ℂ) (t : ℝ) :=
  flowErr P L φ Q n t * kernelPow k w (nextLine n φ t) +
    (slope P L φ n t * (kernelPow k w (nextLine n φ t) - kernelPow k w (follows n φ t))) *
      (speed n t : ℂ)

theorem move_deriv (hc : ContDiff ℝ 1 φ) (P : Polynomial ℂ) (j k : ℕ) (Q : ℕ → Polynomial ℂ)
    (n : ℕ) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun x => moving (Q n) j k w (nextLine n φ x) - moving P j k w (follows n φ x))
      (moveDiff P (j+k+1) k φ Q n w t) t := by
  refine ((moving_deriv (line_deriv (wiggle_smooth hc n) t) (Q n) j k w).sub
    (moving_deriv (follows_der hc n t) P j k w)).congr_deriv ?_
  unfold moveDiff flowErr kernelPow slope nextLine
  ring

theorem Refinement.move_limit (h : Refinement J φ P L Q) (hc : ContDiff ℝ 1 φ)
    (hn : Tendsto N F atTop) (hu : Tendsto u F (𝓝 x)) (hm : ∀ᶠ i in F, u i ∈ J)
    {W : ι → ℂ} (hw : Tendsto W F (𝓝 w)) (k : ℕ) :
    Tendsto (fun i => moveDiff P L k φ Q (N i) (W i) (u i)) F (𝓝 0) := by
  have h1 := ((hw.sub (next_limit hc.continuous hn hu)).pow k).div_const (k.factorial:ℂ)
  have h2 := ((hw.sub (follows_limit hc.continuous hn hu)).pow k).div_const (k.factorial:ℂ)
  have h3 := (slope_limit hc hn hu P L).mul (h1.sub h2)
  rw [sub_self,mul_zero] at h3
  have hl := ((h.error hn hm).mul h1).add (lim_mul_bounded h3
    (Eventually.of_forall fun i => speed_le (N i) (u i)))
  rw [zero_mul,add_zero] at hl
  exact hl

end Curves
end Ensemble

