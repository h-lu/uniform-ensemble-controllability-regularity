module

public import Ens.Statement

/-! Finite-to-one pullback of fine covers with at most one active set of each color. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric
universe v w

/-- The color map is injective on the cells containing each covered point. -/
structure FineCover {Y : Type u} [MetricSpace Y] (S : Set Y) (k : ℕ) (δ : ℝ) (I : Type v) where
  cell : I → Set Y
  color : I → Fin k
  isOpen : ∀ i, IsOpen (cell i)
  covers : ∀ y ∈ S, ∃ i, y ∈ cell i
  mesh : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y < δ
  inj : ∀ x ∈ S, ∀ i j, x ∈ cell i → x ∈ cell j → color i = color j → i = j

namespace FineCover

variable {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y]
  {k : ℕ} {δ ε : ℝ}

def patch (s : Set X) (ε : ℝ) (x : X) : Set X :=
  ball x (ε/2) ∩ ⋂ y ∈ s \ {x}, {a | dist a x < dist a y}

theorem isOpen_patch {s : Set X} (hs : s.Finite) (ε : ℝ) (x : X) :
    IsOpen (patch s ε x) :=
  isOpen_ball.inter (hs.sdiff.isOpen_biInter fun _ _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

theorem mem_patch (s : Set X) (hε : 0 < ε) (x : X) : x ∈ patch s ε x := by
  refine ⟨mem_ball_self (half_pos hε),mem_iInter₂.mpr fun y hy => ?_⟩
  change dist x x < dist x y
  rw [dist_self]
  exact dist_pos.mpr (Ne.symm hy.2)

theorem patch_unique {s : Set X} {a x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (ha : a ∈ patch s ε x) (hb : a ∈ patch s ε y) : x = y := by
  by_contra h
  have hxy : dist a x < dist a y := mem_iInter₂.mp ha.2 y ⟨hy,Ne.symm h⟩
  exact hxy.not_ge (le_of_lt (mem_iInter₂.mp hb.2 x ⟨hx,h⟩))

theorem patch_mesh {s : Set X} {x a b : X} (ha : a ∈ patch s ε x)
    (hb : b ∈ patch s ε x) : dist a b < ε := by
  have h1 := mem_ball.mp ha.1
  have h2 := mem_ball.mp hb.1
  linarith [dist_triangle_right a b x]

variable [CompactSpace X]

/-- Each inverse image is covered by disjoint small open pieces, uniformly
over one neighborhood of the spectral value. -/
theorem pullback (f : C(X,Y)) (hf : ∀ y, {x | f x = y}.Finite) (hε : 0 < ε)
    (hc : ∀ δ : ℝ, 0 < δ → ∃ I : Type w, Nonempty (FineCover (range f) k δ I)) :
    ∃ J : Type (max u w), Nonempty (FineCover (univ : Set X) k ε J) := by
  let F := fun y => {x | f x = y}
  let U := fun y => ⋃ x ∈ F y, patch (F y) ε x
  let V := fun y => (f '' (U y)ᶜ)ᶜ
  have ho (y) : IsOpen (V y) := by
    have hU : IsOpen (U y) := isOpen_iUnion fun x => isOpen_iUnion fun _ =>
      isOpen_patch (hf y) ε x
    exact (hU.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl
  have hm (y) : y ∈ V y := by
    rintro ⟨x,hx,hxy⟩
    exact hx (mem_iUnion₂.mpr ⟨x,hxy,mem_patch _ hε _⟩)
  obtain ⟨δ,hδ,hv⟩ := lebesgue_number_lemma_of_metric (isCompact_range f.continuous) ho
    (fun y _ => mem_iUnion.mpr ⟨y,hm y⟩)
  obtain ⟨I,⟨C⟩⟩ := hc δ hδ
  let I' := {i | (C.cell i ∩ range f).Nonempty}
  have hh (i : I') : ∃ y, C.cell i ⊆ V y := by
    obtain ⟨a,ha,ha'⟩ := i.property
    obtain ⟨y,hy⟩ := hv _ ha'
    exact ⟨y, fun b hb => hy (C.mesh _ _ hb _ ha)⟩
  choose y hy using hh
  let J := Σ i : I', F (y i)
  let cells := fun j : J => (f ⁻¹' C.cell j.1) ∩ patch (F (y j.1)) ε j.2
  refine ⟨J,⟨⟨cells, fun j => C.color j.1, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun j => ((C.isOpen _).preimage f.continuous).inter (isOpen_patch (hf _) _ _)
  · intro x _
    obtain ⟨i,hi⟩ := C.covers _ (mem_range_self x)
    let i' : I' := ⟨i,f x,hi,mem_range_self _⟩
    have hx : x ∈ U (y i') := by
      by_contra hn
      exact hy i' hi ⟨x,hn,rfl⟩
    obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨i',b,hb⟩,hi,hb'⟩
  · exact fun _ _ ha _ hb => patch_mesh ha.2 hb.2
  · rintro x _ ⟨i,a⟩ ⟨j,b⟩ ha hb he
    have hij : i = j := Subtype.ext (C.inj _ (mem_range_self x) _ _ ha.1 hb.1 he)
    subst j
    have hab : a = b := Subtype.ext (patch_unique a.property b.property ha.2 hb.2)
    rw [hab]

end FineCover
end Ensemble

