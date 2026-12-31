module

public import Ens.Mask
public import Ens.Annihilator

/-! Polynomial gluing for finitely many constant left coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

variable {r : Fin n → Vec ℂ n →L[ℂ] ℂ} {z : Fin n → X → ℂ}
  {A : C(X, Mat ℂ n n)} {B : C(X, Mat ℂ n m)}

def Joint (r : Fin n → Vec ℂ n →L[ℂ] ℂ) :=
  Function.Injective (fun v => fun i => r i v)

theorem Joint.small (hr : Joint r) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Vec ℂ n, (∀ i, ‖r i v‖ < δ) → ‖v‖ < ε := by
  let L := LinearMap.pi (fun i => (r i).toLinearMap)
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hr)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (G.continuous_of_finiteDimensional.continuousAt
    (x := 0)) ε he
  refine ⟨δ,hδ,fun v hv => ?_⟩
  have h1 := h (x := L v) (by rw [dist_zero_right]; exact (pi_norm_lt_iff hδ).mpr hv)
  have h2 : G (L v) = v := DFunLike.congr_fun hG v
  rwa [h2,map_zero,dist_zero_right] at h1

def DiagRows (A : C(X,Mat ℂ n n)) (r : Fin n → Vec ℂ n →L[ℂ] ℂ) (z : Fin n → X → ℂ) :=
  ∀ i x v, r i (Matrix.toEuclideanLin (A x) v) = z i x * r i v

variable [CompactSpace X]

def scalarEval (r : Fin n → Vec ℂ n →L[ℂ] ℂ) (i : Fin n) (x : X) : ProfileDual X n :=
  (r i).comp (ContinuousMap.evalCLM ℂ x)

theorem DiagRows.eval (ha : DiagRows A r z) (i : Fin n) (x : X) (f : C(X, Vec ℂ n)) :
    scalarEval r i x (act A f) = z i x * scalarEval r i x f := ha i x (f x)

theorem DiagRows.glue (ha : DiagRows A r z) (hz : Separated z)
    (g : Fin n → C(X,Vec ℂ n)) (hg : ∀ i, g i ∈ krylov A B) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ krylov A B, ∀ j x, ‖r j (f x) - r j (g j x)‖ < ε := by
  let M i j := ‖r j‖ * ‖g i‖
  let C := ∑ i, ∑ j, M i j
  have hn (i j) : 0 ≤ M i j := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j
  let δ := ε/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have he' : δ*C < ε := by
    have : δ*(C+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  choose P hP using hz δ hd
  refine ⟨∑ i, aeval (act A) (P i) (g i), Submodule.sum_mem _ (fun i _ =>
    poly_mem_krylov A B (hg i) _),fun j x => ?_⟩
  change ‖scalarEval r j x (∑ i, aeval (act A) (P i) (g i)) - scalarEval r j x (g j)‖ < ε
  have hm (i) : ‖scalarEval r j x (g i)‖ ≤ ∑ k, M i k :=
    ((r j).le_opNorm (g i x)).trans ((mul_le_mul_of_nonneg_left ((g i).norm_coe_le_norm x)
      (norm_nonneg (r j))).trans (Finset.single_le_sum (f := M i) (fun k _ => hn i k)
        (Finset.mem_univ j)))
  have hsum : ∑ i, selector i j * scalarEval r j x (g i) = scalarEval r j x (g j) := by
    simp [selector]
  rw [map_sum,← hsum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ he')
  unfold C
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eigen_aeval (ha.eval j x),← sub_mul,norm_mul]
  exact mul_le_mul (hP i j x).le (hm i) (norm_nonneg _) hd.le

theorem DiagRows.controllable (ha : DiagRows A r z) (hr : Joint r) (hz : Separated z)
    (hs : ∀ (i : Fin n) (f : C(X,ℂ)), ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ krylov A B, ∀ x, ‖r i (g x) - f x‖ < ε) :
    Controllable A B := by
  apply (controllable_iff_dense _ _).mpr
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := hr.small he
  choose g hg h1 using fun i =>
    hs i ⟨fun x => r i (f x),(r i).continuous.comp f.continuous⟩ _ (half_pos hδ)
  obtain ⟨F,hF,h2⟩ := ha.glue hz g hg (half_pos hδ)
  refine ⟨F,hF,(ContinuousMap.dist_lt_iff he).mpr fun x => ?_⟩
  rw [dist_comm,dist_eq_norm]
  apply h
  intro i
  rw [map_sub,← dist_eq_norm]
  refine (dist_triangle _ (r i (g i x)) _).trans_lt ?_
  simpa only [dist_eq_norm,add_halves] using! add_lt_add (h2 i x) (h1 i x)

end Ensemble

