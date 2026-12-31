module

public import Ens.Rim
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Perturbation to full row rank by successive row translations. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval Module
open scoped ComplexConjugate
namespace Selection

variable {T : Type*} [MetricSpace T] {K : Type} [RCLike K]
  {k m n d j : ℕ} {ε δ : ℝ}

abbrev ListVec (K : Type) (m : ℕ) := Fin m → K
abbrev Rect (K : Type) (k m : ℕ) := Fin k → ListVec K m

def Room (K : Type) [RCLike K] (k m d : ℕ) :=
  ∀ j < k, d + j * finrank ℝ K < m * finrank ℝ K

theorem room_complex (h : 2*k+d ≤ 2*m+1) : Room ℂ k m d := by
  intro j hj
  rw [Complex.finrank_real_complex]
  omega

theorem rows_shift (f : ListVec ℝ d → Rect K k m) (hf : Differentiable ℝ f)
    (h : Room K k m d) (he : 0 < ε) :
    ∃ a : Rect K k m, ‖a‖ < ε ∧ ∀ t, LinearIndependent K (f t + a) := by
  induction k with
  | zero => exact ⟨0,by simpa,fun _ => linearIndependent_empty_type⟩
  | succ k ih =>
    let v (t : ListVec ℝ d) (i : Fin k) := f t i.succ
    have hv : Differentiable ℝ v := by unfold v; fun_prop
    obtain ⟨a,ha,hv'⟩ := ih v hv (fun j hj => h j (by omega))
    let φ (p : ListVec ℝ d × ListVec K k) :=
      (∑ i, p.2 i • (v p.1 + a) i) - f p.1 0
    have hφ : Differentiable ℝ φ := by unfold φ; fun_prop
    have hr : finrank ℝ (ListVec ℝ d × ListVec K k) < finrank ℝ (ListVec K m) := by
      simpa [ListVec,finrank_prod,finrank_pi_fintype] using h k (by omega)
    obtain ⟨b,hb,hb'⟩ := (hφ.dense_compl_range_of_finrank_lt_finrank hr).exists_dist_lt 0 he
    refine ⟨Fin.cons b a,(pi_norm_lt_iff he).mpr ?_,fun t => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hb'
      | succ i => simpa using (norm_le_pi_norm a i).trans_lt ha
    have e : f t + Fin.cons b a = (Fin.cons (f t 0 + b) (v t + a) : Rect K (k+1) m) := by
      funext i
      cases i using Fin.cases <;> simp [v]
    rw [e]
    apply (hv' t).finCons
    intro hs
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    exact hb ⟨(t,c),by simp only [φ,hc,add_sub_cancel_left]⟩

def full (K : Type) [RCLike K] (k m : ℕ) := {A : Rect K k m | LinearIndependent K A}

theorem full_open : IsOpen (full K k m) := isOpen_setOfPred_linearIndependent

theorem full_moves [CompactSpace T] (h : Room K k m d) (ht : Fits T d) :
    CanMove T (full K k m) := by
  obtain ⟨e,hc,hi⟩ := ht
  intro f ε he
  obtain ⟨g,hg,hg'⟩ := smooth_approx hc hi f (half_pos he)
  obtain ⟨a,ha,hh⟩ := rows_shift g hg h (half_pos he)
  refine ⟨⟨fun t => g (e t)+a,(hg.continuous.comp hc).add continuous_const⟩,fun t =>
    ⟨hh _,(dist_triangle _ (g (e t)) _).trans_lt ?_⟩⟩
  rw [← add_halves ε]
  exact add_lt_add (by simpa [dist_eq_norm] using ha) (hg' t)

def mult (A : Rect K k m) : ListVec K m →ₗ[K] ListVec K k := (Matrix.of A).mulVecLin

theorem mult_apply (A : Rect K k m) (x) (i) : mult A x i = ∑ j, A i j * x j := rfl

theorem full_iff {A : Rect K k m} : A ∈ full K k m ↔ Function.Surjective (mult A) := by
  change LinearIndependent K (Matrix.of A).row ↔ Function.Surjective (Matrix.of A).mulVec
  rw [Matrix.mulVec_surjective_iff_rank_eq_card,Matrix.rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

end Selection
end Ensemble

