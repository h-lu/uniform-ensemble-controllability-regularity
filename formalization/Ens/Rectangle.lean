module

public import Ens.Statement

/-! Geometry of the closed axis-parallel rectangles of Theorem D. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {Q : Set ℂ}

def box (a b c e : ℝ) : Set ℂ := {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c e}

theorem box_eq (a b c e : ℝ) : box a b c e =
    Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c e) := rfl

theorem box_interior (a b c e : ℝ) : interior (box a b c e) =
    {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c e} := by
  rw [box_eq,← Homeomorph.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]
  rfl

theorem box_compact (a b c e : ℝ) : IsCompact (box a b c e) := by
  rw [box_eq,Homeomorph.isCompact_preimage]
  exact isCompact_Icc.prod isCompact_Icc

theorem Rectangle.compact (h : Rectangle Q) : IsCompact Q := by
  obtain ⟨a,b,c,e,_,_,rfl⟩ := h
  exact box_compact _ _ _ _

theorem Rectangle.convex (h : Rectangle Q) : Convex ℝ Q := by
  obtain ⟨a,b,c,e,_,_,rfl⟩ := h
  exact ((convex_Icc a b).prod (convex_Icc c e)).linear_preimage
    Complex.equivRealProdCLM.toLinearEquiv.toLinearMap

theorem Rectangle.open_nonempty (h : Rectangle Q) : (interior Q).Nonempty := by
  obtain ⟨a,b,c,e,hab,hce,rfl⟩ := h
  change (interior (box a b c e)).Nonempty
  rw [box_interior]
  obtain ⟨x,hx⟩ := exists_between hab
  obtain ⟨y,hy⟩ := exists_between hce
  exact ⟨⟨x,y⟩,hx,hy⟩

theorem Rectangle.finite (h : Rectangle Q) : volume (interior Q) < ⊤ :=
  (measure_mono interior_subset).trans_lt h.compact.measure_lt_top

end Ensemble

