module

public import Ens.Branch

/-! State dimension, parity and the first width obstruction in Theorem C. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

theorem saturated_empty_interior (ι : K →+* ℂ) (A : C(X,Mat K n n))
    {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
    (hD : ∀ x, D x = (A x).map ι) (hc : Controllable D B) (j : Fin m) :
    interior {z | multiplicity ι A z = m} = ∅ := by
  by_contra h
  obtain ⟨N,hN⟩ := interior_of_closed_cover (nonempty_iff_ne_empty.mpr h)
    (fun N : ℕ => evalSet D B j N) (fun _ => evalSet_closed _ _ _ _)
    (fun _ hz => saturated_eval_cover ι A hD hc hz j)
  rw [evalSet_no_interior hc j (Nat.cast_nonneg N)] at hN
  exact not_nonempty_empty hN

theorem width_two_of_interior (ι : K →+* ℂ) (A : C(X,Mat K n n))
    {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
    (hD : ∀ x, D x = (A x).map ι) (hc : Controllable D B)
    (hy : (interior (spectralSet ι A)).Nonempty) : 2 ≤ m := by
  have h (z) (hz : z ∈ spectralSet ι A) : 0 < multiplicity ι A z ∧ multiplicity ι A z ≤ m :=
    ⟨(encard_pos.mpr hz).trans_le (fiber_encard_le ι A z),
      (multiplicity_le_max ι A hz).trans (maxMultiplicity_le_of_controllable ι A hD hc)⟩
  have ⟨z,hz⟩ := hy
  have hm : 0 < m := by
    have hh := h z (interior_subset hz)
    exact_mod_cast hh.1.trans_le hh.2
  by_contra! hm'
  have hsub : spectralSet ι A ⊆ {z | multiplicity ι A z = m} := by
    intro z hz
    have hc' := h z hz
    have he : m = 1 := by omega
    exact le_antisymm hc'.2 (by simpa only [he,Nat.cast_one] using Order.one_le_iff_ne_zero.mpr hc'.1.ne')
  have hh := (interior_mono hsub) hz
  rw [saturated_empty_interior ι A hD hc ⟨0,hm⟩] at hh
  exact hh

theorem finite_char_roots {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
    (hc : Controllable D B) (z : ℂ) : {x | (D x).charpoly.IsRoot z}.Finite := by
  refine (finite_fiber_of_controllable (RingHom.id ℂ) D (fun _ => rfl) hc z).subset ?_
  exact fun x hx => (fiber_iff (RingHom.id ℂ) D x z).mpr hx

theorem empty_interior_real_axis : interior {z : ℂ | z.im = 0} = ∅ := by
  have ho : IsOpenMap Complex.im := Complex.imCLM.isOpenMap (fun x => ⟨⟨0,x⟩,rfl⟩)
  have hs : Complex.im '' {z : ℂ | z.im = 0} ⊆ {0} := image_subset_iff.mpr fun _ h => h
  have hi := (ho.image_interior_subset _).trans (interior_mono hs)
  rw [interior_singleton] at hi
  exact image_eq_empty.mp (subset_empty_iff.mp hi)

variable {k : ℕ} {S : Set (Vec ℝ k)}

theorem state_complex_obstruction (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hk : 2 ≤ k) (hn : 0 < n) {D : C(S,Mat ℂ n n)} {B : C(S,Mat ℂ n m)}
    (hc : Controllable D B) : k = 2 ∧ 2 ≤ m := by
  have _ := isCompact_iff_compactSpace.mp hS
  obtain ⟨hk',hy⟩ := branch_finite_to_one hS hi hk D isClosed_univ
    (fun x => complex_root hn (D x)) (finite_char_roots hc)
  refine ⟨hk',width_two_of_interior (RingHom.id ℂ) D (fun _ => rfl) hc
    (hy.mono (interior_mono ?_))⟩
  rintro z ⟨_,x,hx⟩
  exact ⟨x,(fiber_iff _ _ _ _).mpr hx⟩

theorem state_real_obstruction (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hk : 2 ≤ k) (hn : 0 < n) {A : C(S,Mat ℝ n n)} {B : C(S,Mat ℝ n m)}
    (hc : Controllable A B) : k = 2 ∧ 2 ≤ m ∧ Even n := by
  have _ := isCompact_iff_compactSpace.mp hS
  have hc' := (controllable_cmatrix_iff A B).mpr hc
  obtain ⟨hk',hm⟩ := state_complex_obstruction hS hi hk hn hc'
  refine ⟨hk',hm,?_⟩
  by_contra he
  have hr := (branch_finite_to_one hS hi hk (cmatrix A)
    (isClosed_eq Complex.continuous_im continuous_const)
    (fun x => real_root (Nat.not_even_iff_odd.mp he) (A x)) (finite_char_roots hc')).2
  have hu := hr.mono (interior_mono inter_subset_left)
  rw [empty_interior_real_axis] at hu
  exact not_nonempty_empty hu

end Ensemble

