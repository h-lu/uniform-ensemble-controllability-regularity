module

public import Ens.Evaluation
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Bounded point evaluations cannot contain a disk. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
variable [CompactSpace X] {D : C(X, Mat ℂ n n)} {B : C(X, Mat ℂ n m)} {j : Fin m}

/-- The Schwarz estimate on an open disk passes from generated profiles to their closure. -/
theorem dist_extracts_le (hc : Controllable D B) {M R : ℝ} {w z : ℂ}
    (hR : 0 < R) (hd : ball z R ⊆ evalSet D B j M) (hw : w ∈ ball z R)
    {L H : ProfileDual X n} (hL : Extracts D B j w L) (hH : Extracts D B j z H)
    (f : C(X,Vec ℂ n)) :
    dist (L f) (H f) ≤ (2 * (M * ‖f‖)) / R * dist w z := by
  let S : Set C(X,Vec ℂ n) := {e | dist (L e) (H e) ≤ (2 * (M * ‖e‖)) / R * dist w z}
  have hs : IsClosed S := isClosed_le (L.continuous.dist H.continuous) (by fun_prop)
  have hgen : Set.range (generate D B) ⊆ S := by
    rintro _ ⟨p,rfl⟩
    change dist (L _) (H _) ≤ _
    rw [hL p, hH p]
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (p j).differentiable.differentiableOn _ hw
    intro y hy
    change dist ((p j).eval y) ((p j).eval z) ≤ 2 * (M * ‖generate D B p‖)
    rw [dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hd hy p) (hd (mem_ball_self hR) p))
  exact closure_minimal hgen hs ((controllable_iff_generate D B).mp hc f)

/-- Separate two disjoint finite fibres with a uniformly bounded profile. -/
theorem extracts_separate (hc : Controllable D B) {w z : ℂ}
    (hd : Disjoint (fiber (RingHom.id ℂ) D w) (fiber (RingHom.id ℂ) D z))
    {L H : ProfileDual X n} (hL : Extracts D B j w L) (hH : Extracts D B j z H) :
    ∃ f : C(X,Vec ℂ n), ‖f‖ ≤ ‖column B j‖ ∧ L f = 0 ∧ H f = 1 := by
  have hD : ∀ x, D x = (D x).map (RingHom.id ℂ) := fun _ => rfl
  have hfin := finite_fiber_of_controllable _ _ hD hc
  obtain ⟨g,hg0,hg1,hg⟩ := exists_continuous_zero_one_of_isClosed
    (hfin w).isClosed (hfin z).isClosed hd
  let f : C(X,Vec ℂ n) := ⟨fun x => g x • column B j x, g.continuous.smul (column B j).continuous⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    change ‖g x • column B j x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg x).2).trans ((column B j).norm_coe_le_norm x)
  · rw [← map_zero L]
    apply eigen_eqOn hD (hL.eigen hc)
    intro x hx
    change g x • column B j x = 0
    rw [show g x = 0 from hg0 hx, zero_smul]
  · have hj : H (column B j) = 1 := by simp [hH.column]
    rw [← hj]
    apply eigen_eqOn hD (hH.eigen hc)
    intro x hx
    change g x • column B j x = _
    rw [show g x = 1 from hg1 hx, one_smul]

omit [CompactSpace X] in
theorem eventually_disjoint_fiber (ι : K →+* ℂ) (A : C(X,Mat K n n)) {z : ℂ}
    (hf : (fiber ι A z).Finite) :
    ∀ᶠ w in 𝓝[≠] z, Disjoint (fiber ι A w) (fiber ι A z) := by
  have hfin := hf.biUnion fun x _ => (operator ι A x).finite_hasEigenvalue
  filter_upwards [hfin.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)] with w hw
  exact disjoint_left.mpr fun x hx hxz => hw (mem_iUnion₂.mpr ⟨x,hxz,hx⟩)

theorem evalSet_no_interior (hc : Controllable D B) (j : Fin m) {M : ℝ} (hM : 0 ≤ M) :
    interior (evalSet D B j M) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨R,hR,hd⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hD : ∀ x, D x = (D x).map (RingHom.id ℂ) := fun _ => rfl
  have hf := finite_fiber_of_controllable _ _ hD hc z
  have hu : ∀ᶠ w in 𝓝 z, (2 * (M * ‖column B j‖)) / R * dist w z < 1 :=
    (isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const))
      continuous_const).mem_nhds (by simp)
  obtain ⟨w,hw,hdis,hlt⟩ := ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hR))).and
      ((eventually_disjoint_fiber _ _ hf).and (hu.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨L,_,hL⟩ := (evalSet_iff D B j hM w).mp (hd hw)
  obtain ⟨H,_,hH⟩ := (evalSet_iff D B j hM z).mp (hd (mem_ball_self hR))
  obtain ⟨f,hf',hl,hh⟩ := extracts_separate hc hdis hL hH
  have he := dist_extracts_le hc hR hd hw hL hH f
  rw [hl,hh,dist_zero_left,norm_one] at he
  exact hlt.not_ge (he.trans (by gcongr))

end Ensemble

