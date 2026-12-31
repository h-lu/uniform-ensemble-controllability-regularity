module

public import Ens.Statement

/-! Local relations with coefficients in a given ring of continuous functions. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {Y I J : Type*} [TopologicalSpace Y] {U : Set Y}

theorem open_ne_zero {f : Y → ℂ} (ho : IsOpen U) (hf : ContinuousOn f U)
    {x : Y} (hx : x ∈ U) (hne : f x ≠ 0) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, f y ≠ 0 := by
  have h : {y | f y ≠ 0} ∈ nhds x :=
    (hf.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds (isOpen_ne.mem_nhds hne)
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds hx) h)
  exact ⟨V,hV.trans inter_subset_left,hVo,⟨x,hxV⟩,fun y hy => (hV hy).2⟩

def RowDep (s : Finset I) (v : I → J → ℂ) : Prop :=
  ∃ c : I → ℂ, (∑ l ∈ s, c l • v l) = 0 ∧ ∃ i ∈ s, c i ≠ 0

def clearPivot (v : I → J → ℂ) (i : I) (j : J) (l : I) : J → ℂ :=
  v i j • v l - v l j • v i

theorem sum_clearPivot (s : Finset I) (v : I → J → ℂ) (i : I) (j : J) (c : I → ℂ) :
    (∑ l ∈ s, c l • clearPivot v i j l) =
      (∑ l ∈ s, (v i j * c l) • v l) - (∑ l ∈ s, c l * v l j) • v i := by
  simp only [clearPivot, smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  exact congrArg (· - _) (Finset.sum_congr rfl fun l _ => by rw [mul_comm])

theorem dep_clearPivot {s : Finset I} {v : I → J → ℂ} {i : I} {j : J}
    (hi : i ∈ s) (hp : v i j ≠ 0) (hd : RowDep s v) :
    RowDep (s.erase i) (clearPivot v i j) := by
  obtain ⟨c,hc,hc'⟩ := hd
  refine ⟨c,?_,?_⟩
  · have he := congrFun hc j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    have hz := Finset.sum_erase_add s (fun l => c l • clearPivot v i j l) hi
    simp only [show clearPivot v i j i = 0 from sub_self _,smul_zero,add_zero] at hz
    rw [hz,sum_clearPivot,he,zero_smul,sub_zero]
    simp_rw [mul_smul,← Finset.smul_sum,hc,smul_zero]
  · by_contra! h
    have he : (∑ l ∈ s.erase i, c l • v l) = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [h l hl,zero_smul]
    rw [← Finset.sum_erase_add _ _ hi, he, zero_add] at hc
    have hci : c i = 0 := (mul_eq_zero.mp (congrFun hc j)).resolve_right hp
    obtain ⟨l,hl,hn⟩ := hc'
    exact hn (if e : l = i then e.symm ▸ hci else h l (Finset.mem_erase.mpr ⟨e,hl⟩))


/-- Fraction-free elimination. The open patch can shrink, but no closure property
under division or differentiation is required of the coefficient ring. -/
theorem patch_relation (P : Subring (Y → ℂ)) (s : Finset I) (v : Y → I → J → ℂ)
    (ho : IsOpen U) (hu : U.Nonempty) (hP : ∀ f ∈ P, ContinuousOn f U)
    (hv : ∀ l j, (fun x => v x l j) ∈ P) (hd : ∀ x ∈ U, RowDep s (v x)) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ ∃ a : I → Y → ℂ, (∀ l, a l ∈ P) ∧
      ∀ x ∈ W, (∑ l ∈ s, a l x • v x l) = 0 ∧ ∃ i ∈ s, a i x ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing U v with
  | _ s ih =>
    by_cases hz : ∀ x ∈ U, ∀ l ∈ s, ∀ j, v x l j = 0
    · refine ⟨U,Subset.rfl,ho,hu,fun _ => 1,fun _ => P.one_mem,fun x hx => ?_⟩
      obtain ⟨c,_,i,hi,_⟩ := hd x hx
      exact ⟨Finset.sum_eq_zero fun l hl => by
        rw [show v x l = 0 from funext (hz x hx l hl),smul_zero], i,hi,one_ne_zero⟩
    push Not at hz
    obtain ⟨x,hx,i,hi,j,hj⟩ := hz
    obtain ⟨V,hV,hVo,hVn,hVz⟩ := open_ne_zero ho (hP _ (hv i j)) hx hj
    let w := fun y => clearPivot (v y) i j
    have hw (l k) : (fun y => w y l k) ∈ P :=
      P.sub_mem (P.mul_mem (hv i j) (hv l k)) (P.mul_mem (hv l j) (hv i k))
    obtain ⟨W,hW,hWo,hWn,b,hb,hb'⟩ := ih (s.erase i) (Finset.erase_ssubset hi) w
      hVo hVn (fun f hf => (hP f hf).mono hV) hw
      (fun y hy => dep_clearPivot hi (hVz y hy) (hd y (hV hy)))
    let p : Y → ℂ := -∑ l ∈ s.erase i, (b l * fun y => v y l j)
    let a (l : I) : Y → ℂ := if l = i then p else (fun y => v y i j) * b l
    refine ⟨W,hW.trans hV,hWo,hWn,a,?_,fun y hy => ?_⟩
    · intro l
      unfold a
      split
      · exact P.neg_mem (P.sum_mem fun l _ => P.mul_mem (hb l) (hv l j))
      · exact P.mul_mem (hv i j) (hb l)
    obtain ⟨he,l,hl,hl'⟩ := hb' y hy
    have ha (k) (hk : k ∈ s.erase i) : a k y = v y i j * b k y := by
      simp only [a,ite_eq_right (Finset.mem_erase.mp hk).1,Pi.mul_apply]
    refine ⟨?_,l,(Finset.mem_erase.mp hl).2,by rw [ha l hl]; exact mul_ne_zero (hVz y (hW hy)) hl'⟩
    rw [← Finset.sum_erase_add _ _ hi, Finset.sum_congr rfl
      (g := fun k => (v y i j * b k y) • v y k) (fun k hk => by rw [ha k hk])]
    have hai : a i y = -∑ k ∈ s.erase i, b k y * v y k j := by
      simp only [a,ite_true,p,Pi.neg_apply,Finset.sum_apply,Pi.mul_apply]
    rw [hai,neg_smul,← sub_eq_add_neg,← sum_clearPivot (s.erase i) (v y) i j (fun k => b k y)]
    exact he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def smoothRing (s : ℕ) (U : Set E) : Subring (E → ℂ) where
  carrier := {f | ContDiffOn ℝ s f U}
  one_mem' := contDiffOn_const
  zero_mem' := contDiffOn_const
  add_mem' h g := ContDiffOn.add h g
  neg_mem' h := ContDiffOn.neg h
  mul_mem' h g := ContDiffOn.mul h g

end Ensemble

