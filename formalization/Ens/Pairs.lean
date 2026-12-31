module

public import Ens.RealBlock

/-! Conjugate pairing and simultaneous separation in the finite even-dimensional model. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

open Complex
variable {σ : Fin n → Fin n} {z : Fin n → ℂ}

def mirror (b : Bool) : ℂ →L[ℝ] ℂ :=
  if b then Complex.conjCLE.toContinuousLinearMap else ContinuousLinearMap.id ℝ ℂ

theorem mirror_toggle (b) (x) : mirror (!b) x = conj (mirror b x) := by
  cases b
  · rfl
  · exact (starRingEnd_self_apply x).symm

theorem mirror_dist (b) (x y) : dist (mirror b x) (mirror b y) = dist x y := by
  cases b
  · rfl
  · exact Complex.dist_conj_conj _ _

theorem mirror_re (b) (x) : (mirror b x).re = x.re := by cases b <;> rfl

theorem mirror_inj (i : Fin n) : Function.Injective (fun b => mirror b (node i)) := by
  intro b d h
  cases b <;> cases d
  · rfl
  · have he : (1:ℝ) = -1 := congrArg Complex.im h
    norm_num at he
  · have he : (-1:ℝ) = 1 := congrArg Complex.im h
    norm_num at he
  · rfl

variable (e : Fin n ≃ Fin l × Bool)

def mate (i : Fin n) := e.symm ((e i).1, !(e i).2)
def pairNode (i : Fin n) := mirror (e i).2 (node (e i).1)

theorem mate_inv : Function.Involutive (mate e) := by
  intro i
  simp [mate]

theorem pairNode_inj : Function.Injective (pairNode e) := by
  intro i j h
  have h1 : (e i).1 = (e j).1 := node_distinct (by
    simpa only [pairNode,mirror_re] using congrArg Complex.re h)
  apply e.injective
  refine Prod.ext h1 (mirror_inj (e j).1 ?_)
  unfold pairNode at h
  rwa [h1] at h

theorem pairNode_neg (i) : (pairNode e i).re < 0 := by
  rw [pairNode,mirror_re]; apply node_neg

def pairShift (t : ℝ) (i : Fin n) (x : S) :=
  mirror (e i).2 (shift t (e i).1 x)

theorem pairShift_mate (t : ℝ) (x : S) (i : Fin n) :
    pairShift e t (mate e i) x = conj (pairShift e t i x) := by
  simp only [pairShift,mate,Equiv.apply_symm_apply,mirror_toggle]

def pairLinear (t : ℝ) : Vec ℝ 2 →ₗ[ℝ] (Fin n → ℂ) :=
  LinearMap.pi fun i => (mirror (e i).2).toLinearMap.comp (t • plane)

theorem pairLinear_shift (t : ℝ) (x : S) :
    pairLinear e t x + pairNode e = fun i => pairShift e t i x := by
  funext i
  rw [Pi.add_apply,pairShift,shift,map_add]
  rfl

theorem paired_template (hc : IsCompact S) (e : Fin n ≃ Fin l × Bool) :
    Nonempty (Template Complex.ofRealHom S n) := by
  obtain ⟨δ,hδ,h⟩ := near_centers (X := S) (pairNode_inj e) (pairNode_neg e)
  obtain ⟨t,ht,hb⟩ := small_plane hc hδ
  have h1 (i : Fin n) (x : S) : dist (pairShift e t i x) (pairNode e i) < δ := by
    rw [pairShift,pairNode,mirror_dist,shift_dist]
    exact hb x
  obtain ⟨hz,hl⟩ := h _ h1
  let L := (realBlock (mate e)).comp (pairLinear e t)
  let D := realBlock (mate e) (pairNode e)
  have hD (x : S) : L x + D = realBlock (mate e) (fun i => pairShift e t i x) := by
    rw [← pairLinear_shift,map_add]
    rfl
  refine ⟨⟨L,D,up t,up_smooth t,?_,blockCoordinate (mate e),blockCoordinate_joint (mate_inv e),
    blockCoordinate_unit _,pairShift e t,hz,hl,?_,?_⟩⟩
  · intro x
    rw [hD]
    exact realBlock_normal (mate_inv e) (pairShift_mate e t x)
  · intro i x v
    rw [hD]
    exact blockCoordinate_action (mate_inv e) (pairShift_mate e t x) i v
  · refine ⟨fun i => shift t (e i).1,fun _ => shift_cont _ _,fun _ => shift_inj ht _,
      fun _ => shift_img _ _,fun i => ?_⟩
    unfold pairShift
    cases (e i).2
    · exact .inl rfl
    · exact .inr rfl

theorem real_template (hc : IsCompact S) (he : Even n) :
    Nonempty (Template Complex.ofRealHom S n) := by
  obtain ⟨l,hl⟩ := he
  exact paired_template hc (Fintype.equivOfCardEq (β := Fin l × Bool) (by simp [hl,mul_two]))

end Ensemble

