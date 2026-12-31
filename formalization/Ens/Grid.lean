module

public import Ens.Cover
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! Shifted square grids give the two planar multiplicity bounds. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric

namespace Grid

def band (i : ℕ) (j : ℤ) := Ioo ((i:ℝ) + 3 * j) ((i:ℝ) + 3 * (j+1 : ℝ))
def inside (x : ℝ) (i : ℕ) := ∃ j, x ∈ band i j

theorem boundary {x : ℝ} {i : ℕ} (h : ¬inside x i) : ∃ j : ℤ, x = (i:ℝ) + 3 * j := by
  let j := ⌊(x-i)/3⌋
  have ha : (j:ℝ) ≤ (x-i)/3 := Int.floor_le _
  have hb : (x-i)/3 < (j:ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨j,le_antisymm ?_ (by linarith)⟩
  by_contra! he
  exact h ⟨j,he,by linarith⟩

theorem one_of_two (x : ℝ) {i k : ℕ} (hi : i < 3) (hk : k < 3) (hne : i ≠ k) :
    inside x i ∨ inside x k := by
  by_contra! h
  obtain ⟨a,ha⟩ := boundary h.1
  obtain ⟨b,hb⟩ := boundary h.2
  have he : (i:ℤ) + 3*a = (k:ℤ) + 3*b := by exact_mod_cast ha.symm.trans hb
  omega

theorem integer_of_miss {x : ℝ} {i : ℕ} (h : ¬inside x i) : ∃ a : ℤ, x = a := by
  obtain ⟨a,ha⟩ := boundary h
  exact ⟨i + 3 * a, by push_cast; exact ha⟩

theorem unique {x : ℝ} {i : ℕ} {j l : ℤ} (hj : x ∈ band i j) (hl : x ∈ band i l) : j = l := by
  have aux {a b : ℤ} (ha : x ∈ band i a) (hb : x ∈ band i b) (hab : a < b) : False := by
    have he : (a:ℝ) + 1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith [ha.2, hb.1]
  exact le_antisymm (le_of_not_gt (aux hl hj)) (le_of_not_gt (aux hj hl))

theorem common_band {x y : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hw : 3 ≤ k ∨ ¬ ((∃ a : ℤ, x = a) ∧ ∃ b : ℤ, y = b)) :
    ∃ i : Fin k, inside x i ∧ inside y i := by
  by_contra hn
  have h0 : ¬(inside x 0 ∧ inside y 0) := fun h => hn ⟨⟨0,by omega⟩,h⟩
  have h1 : ¬(inside x 1 ∧ inside y 1) := fun h => hn ⟨⟨1,by omega⟩,h⟩
  have xy (z : ℝ) : inside z 0 ∨ inside z 1 :=
    one_of_two z (by decide) (by decide) (by decide)
  rcases hw with h|h
  · have h2 : ¬(inside x 2 ∧ inside y 2) := fun hh => hn ⟨⟨2,by omega⟩,hh⟩
    have h02 (z : ℝ) : inside z 0 ∨ inside z 2 :=
      one_of_two z (by decide) (by decide) (by decide)
    have h12 (z : ℝ) : inside z 1 ∨ inside z 2 :=
      one_of_two z (by decide) (by decide) (by decide)
    have ht (z : ℝ) (w : ℝ) (g0 : ¬(inside z 0 ∧ inside w 0))
        (g1 : ¬(inside z 1 ∧ inside w 1)) : inside z 2 := by
      by_contra he
      exact (xy w).elim (fun hh => g0 ⟨(h02 z).resolve_right he,hh⟩)
        (fun hh => g1 ⟨(h12 z).resolve_right he,hh⟩)
    exact h2 ⟨ht x y h0 h1,ht y x (h0 ∘ And.symm) (h1 ∘ And.symm)⟩
  · apply h
    exact ⟨(xy y).elim (fun a => integer_of_miss (i := 0) (fun b => h0 ⟨b,a⟩))
        (fun a => integer_of_miss (i := 1) (fun b => h1 ⟨b,a⟩)),
      (xy x).elim (fun a => integer_of_miss (i := 0) (fun b => h0 ⟨a,b⟩))
        (fun a => integer_of_miss (i := 1) (fun b => h1 ⟨a,b⟩))⟩

def offset (r : ℝ) (p : ℤ × ℤ) : ℂ := ⟨p.1 * r, p.2 * r⟩

theorem choose_shift {S : Set ℂ} (hcl : IsClosed S) (h : interior S = ∅) (r : ℝ) :
    ∃ a : ℂ, ∀ p, a + offset r p ∉ S := by
  let U := fun p => (fun x => x + offset r p) ⁻¹' Sᶜ
  have hd : Dense Sᶜ := by rw [dense_iff_closure_eq,closure_compl,h,compl_empty]
  have ho (p) : IsOpen (U p) := hcl.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hU (p) : Dense (U p) := hd.preimage (isOpenMap_add_right _)
  obtain ⟨a,h⟩ := (dense_iInter_of_isOpen ho hU).nonempty
  exact ⟨a,mem_iInter.mp h⟩

theorem diameter {x y a r : ℝ} {i : ℕ} {j : ℤ} (hr : 0 < r)
    (hx : (x-a)/r ∈ band i j) (hy : (y-a)/r ∈ band i j) :
    |x-y| < 3 * r := by
  rw [abs_lt]
  constructor <;> linarith [(lt_div_iff₀ hr).mp hx.1, (div_lt_iff₀ hr).mp hx.2,
    (lt_div_iff₀ hr).mp hy.1, (div_lt_iff₀ hr).mp hy.2]


theorem fine_planar {S : Set ℂ} (hcl : IsClosed S) {k : ℕ} (hk : 2 ≤ k)
    (hs : 3 ≤ k ∨ interior S = ∅) (δ : ℝ) (hδ : 0 < δ) :
    ∃ I : Type, Nonempty (FineCover S k δ I) := by
  let r := δ / 7
  have hr : 0 < r := by unfold r; positivity
  have hsh : ∃ a : ℂ, 3 ≤ k ∨ ∀ p, a + offset r p ∉ S := by
    rcases hs with h|h
    · exact ⟨0,Or.inl h⟩
    obtain ⟨a,h⟩ := choose_shift hcl h r
    exact ⟨a,Or.inr h⟩
  obtain ⟨a,ha⟩ := hsh
  let re := fun z : ℂ => (z.re-a.re)/r
  let im := fun z : ℂ => (z.im-a.im)/r
  let I := Fin k × ℤ × ℤ
  let U := fun p : I => (re ⁻¹' band p.1 p.2.1) ∩ (im ⁻¹' band p.1 p.2.2)
  refine ⟨I,⟨⟨U,Prod.fst,?_,?_,?_,?_⟩⟩⟩
  · intro p
    exact (isOpen_Ioo.preimage ((Complex.continuous_re.sub continuous_const).div_const _)).inter
      (isOpen_Ioo.preimage ((Complex.continuous_im.sub continuous_const).div_const _))
  · intro z hz
    have hw : 3 ≤ k ∨ ¬ ((∃ l : ℤ, re z = l) ∧ ∃ l : ℤ, im z = l) := by
      refine ha.imp_right fun hh => ?_
      rintro ⟨⟨l,hl⟩,q,hq⟩
      apply hh (l,q)
      have he : a + offset r (l,q) = z := by
        apply Complex.ext
        · change a.re + l*r = z.re
          linarith [(div_eq_iff hr.ne').mp hl]
        · change a.im + q*r = z.im
          linarith [(div_eq_iff hr.ne').mp hq]
      rwa [he]
    obtain ⟨i,⟨l,hl⟩,q,hq⟩ := common_band hk hw
    exact ⟨(i,l,q),hl,hq⟩
  · rintro p x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    have he := diameter hr hx hy
    have hf := diameter hr hx' hy'
    unfold r at he hf
    linarith
  · rintro z _ ⟨i,l,q⟩ ⟨i',l',q'⟩ hx hy he
    change i = i' at he
    subst i'
    exact Prod.ext rfl (Prod.ext (unique hx.1 hy.1) (unique hx.2 hy.2))

end Grid
end Ensemble

