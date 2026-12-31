module

public import Ens.Det

/-! Bounded evaluation on real intervals and the sign obstruction to density. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

theorem extracts_continuousOn {Y : Type*} [TopologicalSpace Y] {Z : Y → ℂ} (hZ : Continuous Z)
    {S : Set Y} {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)} {j : Fin m}
    (hc : Controllable D B) {M : ℝ} (hm : 0 < M) {L : Y → ProfileDual X n}
    (hL : ∀ y ∈ S, ‖L y‖ ≤ M ∧ Extracts D B j (Z y) (L y))
    (f : C(X,Vec ℂ n)) : ContinuousOn (fun y => L y f) S := by
  rw [Metric.continuousOn_iff']
  intro y hy ε hε
  obtain ⟨g,⟨p,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp
    ((controllable_iff_generate D B).mp hc f) (ε/3/M) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ hm,mul_comm] at hp
  have hdist (x) (hx : x ∈ S) : dist (L x f) ((p j).eval (Z x)) < ε/3 := by
    rw [← (hL x hx).2 p,dist_eq_norm,← map_sub]
    exact ((L x).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right
      (hL x hx).1 (norm_nonneg _)).trans_lt hp)
  have h := (Metric.continuousOn_iff'.mp
    ((p j).continuous.comp hZ).continuousOn y hy (ε/3) (by positivity))
  filter_upwards [h,self_mem_nhdsWithin] with x hxy hx
  have hdy := hdist y hy
  rw [dist_comm] at hdy
  apply lt_of_le_of_lt (dist_triangle4 _ ((p j).eval (Z x)) ((p j).eval (Z y)) _)
  change dist ((p j).eval (Z x)) ((p j).eval (Z y)) < _ at hxy
  linarith [hdist x hx]

theorem interval_in_closed_cover {S : ℕ → Set ℝ} (hcl : ∀ k, IsClosed (S k))
    {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ ⋃ k, S k) :
    ∃ k u v, u < v ∧ Icc u v ⊆ S k := by
  by_contra h
  have hd (k) : Dense (S k)ᶜ := by
    apply dense_compl_of_interior_empty
    by_contra he
    exact h ⟨k, has_interval (nonempty_iff_ne_empty.mpr he)⟩
  have hD := dense_iInter_of_isOpen (fun k => (hcl k).isOpen_compl) hd
  obtain ⟨x,hx,hx'⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hs (Ioo_subset_Icc_self hx))
  exact mem_iInter.mp hx' k hk

variable {A : C(X,Mat ℝ n n)} {B : C(X,Mat ℝ n m)}

theorem full_interval (hc : Controllable A B) (h : ¬NoRealInterval Complex.ofRealHom A m) :
    ∃ N a b, a < b ∧ Icc a b ⊆ Complex.ofReal ⁻¹' fullSet (cmatrix A) (cmatrix B) N := by
  unfold NoRealInterval at h
  obtain ⟨a,b,hab,hs⟩ := not_not.mp h
  have hC := (controllable_cmatrix_iff A B).mpr hc
  apply interval_in_closed_cover
    (fun k => (fullSet_closed _ _ k).preimage Complex.continuous_ofReal) hab
  intro t ht
  have hE : fullEvaluation (cmatrix A) (cmatrix B) t := by
    intro j
    obtain ⟨L,_,hL⟩ := saturated_extracts _ _ (cmatrix_apply A) hC (hs t ht).2 j
    exact ⟨L,hL⟩
  exact mem_iUnion.mpr (fullSet_cover _ _ hE)

def realFunctional (L : ProfileDual X n) : Functional X ℝ n :=
  Complex.reCLM.comp ((L.restrictScalars ℝ).comp complexProfile)

theorem realFunctional_eigen {j : Fin m} {t : ℝ} {L : ProfileDual X n}
    (hc : Controllable A B) (hL : Extracts (cmatrix A) (cmatrix B) j t L)
    (f : C(X,Vec ℝ n)) :
    realFunctional L (act A f) = t * realFunctional L f := by
  change (L (complexProfile (act A f))).re = t * (L (complexProfile f)).re
  rw [complexProfile_act,hL.eigen ((controllable_cmatrix_iff A B).mpr hc)]
  simp

theorem realFunctional_columns {t : ℝ} {L : Fin m → ProfileDual X n}
    (hL : ∀ j, Extracts (cmatrix A) (cmatrix B) j t (L j)) :
    sampleMatrix (realFunctional ∘ L) B = 1 := by
  ext i j
  change (L i (complexProfile (column B j))).re = _
  rw [complexProfile_column, (hL i).column, Matrix.one_apply]
  split <;> simp


theorem no_real_interval_of_dense (hc : Controllable A B) (j : Fin m)
    (hd : Dense {U : C(X, Mat ℝ n m) | Controllable A U}) :
    NoRealInterval Complex.ofRealHom A m := by
  by_contra hn
  obtain ⟨N,a,b,hab,hsub⟩ := full_interval hc hn
  let M := (N : ℝ) + 1
  have hp : 0 < M := by dsimp [M]; positivity
  have hev (t : ℝ) (i : Fin m) : ∃ L : ProfileDual X n, t ∈ Icc a b →
      ‖L‖ ≤ M ∧ Extracts (cmatrix A) (cmatrix B) i t L := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨L,hL,he⟩ := (evalSet_iff _ _ i (Nat.cast_nonneg N) t).mp
        (mem_iInter.mp (hsub ht) i)
      exact ⟨L,fun _ => ⟨hL.trans (le_add_of_nonneg_right zero_le_one),he⟩⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose L hL using hev
  let R := fun t => realFunctional ∘ L t
  have he (t) (ht : t ∈ Icc a b) (i : Fin m) (f) : R t i (act A f) = t * R t i f :=
    realFunctional_eigen hc (hL t i ht).2 f
  have hB (t) (ht : t ∈ Icc a b) : sampleMatrix (R t) B = 1 :=
    realFunctional_columns fun i => (hL t i ht).2
  let d := fun U t => (sampleMatrix (R t) U).det
  have hcont (U) : ContinuousOn (d U) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    have hh := extracts_continuousOn Complex.continuous_ofReal
      ((controllable_cmatrix_iff A B).mpr hc) hp (L := fun t => L t i)
      (fun t ht => hL t i ht) (complexProfile (column U k))
    exact continuousOn_iff_continuous_domRestrict.mp (Complex.continuous_re.comp_continuousOn hh)
  let V := {U | d U a < 0} ∩ {U | 0 < d U b}
  have ho : IsOpen V := (isOpen_lt (sampleMatrix_continuous (R a)) continuous_const).inter
    (isOpen_lt continuous_const (sampleMatrix_continuous (R b)))
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hv : signInput A B j c ∈ V := by
    have ha := left_mem_Icc.mpr hab.le
    have hb := right_mem_Icc.mpr hab.le
    exact ⟨(signInput_det (he a ha) (hB a ha) j c).trans_lt (sub_neg.mpr hac),
      (sub_pos.mpr hcb).trans_eq (signInput_det (he b hb) (hB b hb) j c).symm⟩
  obtain ⟨U,⟨ha,hb⟩,hU⟩ := hd.inter_open_nonempty _ ho ⟨_,hv⟩
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc hab.le (hcont U) (show (0:ℝ) ∈ Icc _ _ from
    ⟨le_of_lt ha,le_of_lt hb⟩)
  exact sampleMatrix_nonsingular hU (he t ht) (hB t ht) ht0

/-- The entire genericity assertion of A. -/
theorem generic_A (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ) :
    BothFields fun K _ ι isReal => ∀ A : C(X, Mat K n n), ∀ m : ℕ, 0 < m → minInputs A ≤ m →
      let good := {B : C(X, Mat K n m) | Controllable A B}
      IsGδ good ∧ (Dense good ↔ ¬ isReal ∨ NoRealInterval ι A m) := by
  constructor
  · intro A m hm h
    obtain ⟨B,hB⟩ := (minInputs_le_iff A hm).mp h
    exact ⟨isGδ_controllable A,
      fun hd => Or.inr (no_real_interval_of_dense hB ⟨0,hm⟩ hd),
      fun hn => dense_good_real A hm h (hn.resolve_left (not_not.mpr trivial))⟩
  · intro A m hm h
    exact ⟨isGδ_controllable A,fun _ => Or.inl id,fun _ => dense_good_complex A hm h⟩

end Ensemble

