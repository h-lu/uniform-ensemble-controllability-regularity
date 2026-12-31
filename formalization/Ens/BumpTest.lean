module

public import Ens.WeakRows
public import Ens.Lipschitz

/-! Bounded Lipschitz functions separate each nonzero member of a finite left-row space. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

variable {Γ Λ : Set (X × ℂ)} {ρ : Prop} {x : X} {M : ℝ}

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

theorem bl_single (s : Finset X) (x : s) (i : Fin n) :
    ∃ (f : C(X,V n)) (d : ℝ), f ∈ BL X n ∧ 0 < d ∧
      f x = (d:ℂ) • EuclideanSpace.single i 1 ∧ ∀ y : s, y ≠ x → f y = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (s.erase (x:X)).finite_toSet.isClosed.isOpen_compl
    x.val (by simp)
  let d := min r 1
  have hd : 0 < d := lt_min hr one_pos
  let g (y) := max (d - dist y x.val) 0
  have hl : LipschitzWith 1 (fun y => d - dist y x.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_dist_sub_le _ _ _
  have hg : LipschitzWith 1 g := hl.max_const _
  let a : V n := EuclideanSpace.single i 1
  have ha : ‖a‖ = 1 := (PiLp.norm_single _ _ _ _).trans norm_one
  let f y := (g y : ℂ) • a
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    unfold f
    rw [dist_eq_norm,← sub_smul,norm_smul,ha,mul_one,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact hg.dist_le_mul _ _
  refine ⟨⟨f,hf.continuous⟩,d,⟨(ContinuousMap.norm_le _ zero_le_one).mpr fun y => ?_,hf⟩,
    hd,?_,fun y h => ?_⟩
  · change ‖f y‖ ≤ 1
    unfold f
    rw [norm_smul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (le_max_right _ _)]
    exact max_le ((sub_le_self _ dist_nonneg).trans (min_le_right _ _)) zero_le_one
  · change f x = _
    simp [f,g,a,hd.le]
  change f y = _
  have hy : r ≤ dist (y:X) x := le_of_not_gt fun ht =>
    hs (mem_ball.mpr ht) (Finset.mem_erase.mpr ⟨fun he => h (Subtype.ext he),y.property⟩)
  have hz : g y = 0 := max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hy))
  simp [f,hz]

theorem bl_detect (hl : ℓ ∈ leftRows ι A z) (hn : ℓ ≠ 0) :
    ∃ f : BL X n, ℓ f ≠ 0 := by
  have hf := Exists.fst hl
  rw [leftRows_eq_range ι A z hf] at hl
  obtain ⟨a,rfl⟩ := hl
  by_contra! h
  apply hn
  suffices a = 0 by rw [this,map_zero]
  funext x
  apply Subtype.ext
  ext i
  obtain ⟨f,d,hf',hd,hf0,hf1⟩ := bl_single hf.toFinset x i
  have he := h ⟨f,hf'⟩
  change rowSum _ _ _ _ a f = 0 at he
  rw [rowSum_apply,Finset.sum_eq_single x,hf0] at he
  · change pairRow (a x).val ((d:ℂ) • EuclideanSpace.single i 1) = 0 at he
    rw [map_smul,smul_eq_mul,mul_eq_zero] at he
    exact (dotProduct_single_one _ _).symm.trans
      (he.resolve_left (Complex.ofReal_ne_zero.mpr hd.ne'))
  · intro y _ hne
    rw [hf1 _ hne]
    exact dotProduct_zero _
  · simp


theorem bl_of_test {Z : Set ℂ} (hD : ∀ x, D x = (A x).map ι) (hf : ∀ z, (fiber ι A z).Finite)
    (hk : IsCompact Z) {t : ℝ} (ht : 0 < t)
    (htest : ∀ z ∈ Z, ∀ ℓ ∈ leftRows ι A z, ‖ℓ‖ = 1 → ∃ i, t ≤ ‖ℓ (B i)‖) :
    ∃ η > 0, ∀ z ∈ Z, ENNReal.ofReal η ≤ separation ι A z := by
  let S := rowBall D (graph D) Z 1 ∩ {p | ∃ i, t ≤ ‖strong p.2 (B i)‖}
  have hS : IsCompact S := by
    apply (compact_rows D (graph_compact D) hk 1).inter_right
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (row_eval_cont _).norm
  obtain ⟨η,hη,h⟩ := compact_lower hS (fun f : BL X n => row_eval_cont f.val) (by
    rintro p ⟨⟨_,_,hp⟩,i,hi⟩
    apply bl_detect (rows_le_left hD (hf _) hp)
    exact fun he => by rw [he,zero_apply,norm_zero] at hi; exact ht.not_ge hi)
  refine ⟨η,hη,fun z hz => le_iInf fun ℓ => ?_⟩
  let p : RowPair X n := (z,StrongDual.toWeakDual ℓ.val)
  have hp : p ∈ S := ⟨⟨hz,ℓ.property.2.le,left_le_rows hD ℓ.property.1⟩,
    htest z hz _ ℓ.property.1 ℓ.property.2⟩
  obtain ⟨f,hf'⟩ := h p hp
  refine le_iSup_of_le (⟨f.val,f.property⟩ :
    {e : C(X,V n) // ‖e‖ ≤ 1 ∧ LipschitzWith 1 e}) ?_
  change ENNReal.ofReal η ≤ ‖ℓ.val f.val‖ₑ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hf'.le

end Primary
end Ensemble
