module

public import Ens.Plane

/-! The affine normal realization over the complex field. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

theorem diag_apply (v : Vec ℂ n) (d : Fin n → ℂ) (i) :
    (Matrix.toEuclideanLin (Matrix.diagonal d) v) i = d i * v i := by
  change (Matrix.diagonal d *ᵥ v.ofLp) i = _
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem complex_template (hc : IsCompact S) (n : ℕ) :
    Nonempty (Template (RingHom.id ℂ) S n) := by
  obtain ⟨δ,hδ,h⟩ := near_centers (X := S) (node_inj (n := n)) node_neg
  obtain ⟨t,ht,hb⟩ := small_plane hc hδ
  obtain ⟨hz,hl⟩ := h (shift t) (fun i x => (shift_dist _ _ _).trans_lt (hb x))
  let L : Vec ℝ 2 →ₗ[ℝ] Mat ℂ n n :=
    (Matrix.diagonalLinearMap _ ℝ ℂ).comp (LinearMap.pi fun _ => t • plane)
  have hL (x : S) : L x + Matrix.diagonal node = Matrix.diagonal (fun i => shift t i x) :=
    Matrix.diagonal_add (fun _ => t • plane x) node
  refine ⟨⟨L,Matrix.diagonal node,up t,up_smooth t,?_,fun i => EuclideanSpace.proj i,?_,
    fun _ => rfl,shift t,hz,hl,?_,⟨shift t,shift_cont t,shift_inj ht,shift_img t,fun _ => .inl rfl⟩⟩⟩
  · intro x
    rw [hL,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · intro v w h
    ext i
    exact congrFun h i
  · intro i x v
    rw [hL]
    exact diag_apply v _ i

end Ensemble

