module

public import Ens.Glue
public import Ens.Tietze
public import Ens.ColumnReg

/-! Common vertical coefficients on direct and conjugate spectral coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

variable [CompactSpace X] {y : X → ℝ} {w z : X → ℂ} {Q : Set ℂ}

def OnImage (w : X → ℂ) (y : X → ℝ) (b : Fin m → ℝ → ℝ) :=
  ∀ (f : C(X,ℂ)) (ε : ℝ), 0 < ε → ∃ P : Fin m → Polynomial ℂ,
    ∀ x, ‖(∑ j, (P j).eval (w x) * (b j (y x) : ℂ)) - f x‖ < ε

variable {b : Fin m → ℝ → ℝ}

theorem RowDense.onImage (hb : RowDense Q b) (hc : Continuous w) (hi : Function.Injective w)
    (hw : range w ⊆ Q) (hy : ∀ x, (w x).im = y x) : OnImage w y b := by
  intro f ε he
  obtain ⟨g,hg⟩ := tietze_complex (hc.isClosedEmbedding hi) f
  obtain ⟨P,hP⟩ := hb g g.continuous ε he
  refine ⟨P,fun x => ?_⟩
  have hx := hP (w x) (hw ⟨x,rfl⟩)
  unfold rowVal at hx
  rw [Finset.sum_apply,hg] at hx
  simpa only [Pi.mul_apply,vertical,ev,hy,mul_comm] using hx

omit [CompactSpace X] in
theorem OnImage.reflect (hw : OnImage w y b) : OnImage (fun x => conj (w x)) y b := by
  intro f ε he
  obtain ⟨P,hP⟩ := hw ⟨fun x => conj (f x),continuous_star.comp f.continuous⟩ ε he
  refine ⟨fun j => (P j).map (starRingEnd ℂ),fun x => ?_⟩
  have h : ‖(∑ j, (P j).eval (w x) * (b j (y x) : ℂ)) - conj (f x)‖ < ε := hP x
  rw [← Complex.norm_conj] at h
  simp only [eval_map_apply,map_sub,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply] at h ⊢
  exact h

omit [CompactSpace X] in
theorem OnImage.shift [NeZero m] (hw : OnImage w y b) (hb : ∀ t, b 0 t = 1)
    (a : Fin m → ℂ) (ha : a 0 = 0) (f : C(X,ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Fin m → Polynomial ℂ, ∀ x,
      ‖(∑ j, (P j).eval (w x) * (a j + (b j (y x) : ℂ))) - f x‖ < ε := by
  obtain ⟨P,hP⟩ := hw f ε he
  let R := ∑ j, P j * C (a j)
  refine ⟨fun j => P j - (Pi.single (0 : Fin m) R : Fin m → Polynomial ℂ) j,fun x => ?_⟩
  simp only [eval_sub,sub_mul,Finset.sum_sub_distrib]
  have hR : (∑ j, ((Pi.single (0 : Fin m) R : Fin m → Polynomial ℂ) j).eval (w x) * (a j + (b j (y x) : ℂ))) =
      ∑ j, (P j).eval (w x) * a j := by
    rw [Finset.sum_eq_single 0]
    · simp [ha,hb,R,eval_finsetSum]
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  rw [hR]
  simp only [mul_add,Finset.sum_add_distrib,add_sub_cancel_left]
  exact hP x

structure Imaging (z : Fin n → X → ℂ) (y : X → ℝ) where
  w : Fin n → X → ℂ
  continuous : ∀ i, Continuous (w i)
  inj : ∀ i, Function.Injective (w i)
  im : ∀ i x, (w i x).im = y x
  pair : ∀ i, z i = w i ∨ z i = fun x => conj (w i x)

variable {A : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
  {r : Fin n → Vec ℂ n →L[ℂ] ℂ} {Z : Fin n → X → ℂ}

theorem Imaging.row (h : Imaging Z y) (s : ℕ) :
    ∃ a : ℝ → ℝ, LipschitzWith 1 a ∧ ∀ i, OnImage (Z i) y (baseRow s a) := by
  have hc : IsCompact (⋃ i, range (h.w i)) := isCompact_iUnion fun i =>
    isCompact_range (h.continuous i)
  obtain ⟨a,ha,hb⟩ := baseRow_dense hc s
  refine ⟨a,ha,fun i => ?_⟩
  have hh := hb.onImage (h.continuous i) (h.inj i) (subset_iUnion (fun i => range (h.w i)) i) (h.im i)
  rcases h.pair i with e|e
  · rw [e]; exact hh
  · rw [e]; exact hh.reflect

theorem DiagRows.driven [NeZero m] (h : DiagRows A r Z) (hr : Joint r)
    (hz : Separated Z) (hb : ∀ i, OnImage (Z i) y b) (h0 : ∀ t, b 0 t = 1)
    (hB : ∀ i, ∃ a : Fin m → ℂ, a 0 = 0 ∧ ∀ j x,
      r i (column B j x) = a j + (b j (y x) : ℂ)) : Controllable A B := by
  refine h.controllable hr hz fun i f ε he => ?_
  obtain ⟨a,ha,hc⟩ := hB i
  obtain ⟨P,hP⟩ := (hb i).shift h0 a ha f he
  refine ⟨generate A B P,generate_mem A B P,fun x => ?_⟩
  change ‖scalarEval r i x (generate A B P) - f x‖ < ε
  have heq (j) : scalarEval r i x (column B j) = _ := hc j x
  rw [eigen_generate B (h.eval i x)]
  simp_rw [heq]
  exact hP x

end Ensemble

