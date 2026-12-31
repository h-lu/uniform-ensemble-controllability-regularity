module

public import Ens.Rank
public import Mathlib.Analysis.Convex.PartitionOfUnity

/-! Eigenspaces of the Banach transpose and finite spectral support. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

/-- Lift pointwise solvability to uniform approximate solvability. -/
theorem mem_closure_act (B : C(X,Mat K n m)) (f : C(X,Vec K n))
    (hp : ∀ x, f x ∈ LinearMap.range (Matrix.toEuclideanLin (B x))) :
    f ∈ closure (Set.range (act B)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let U := fun x => (Matrix.toEuclideanLin (B x)) ⁻¹' Metric.ball (f x) ε
  have hc (x) : Convex ℝ (U x) :=
    (convex_ball (f x) ε).linear_preimage ((Matrix.toEuclideanLin (B x)).restrictScalars ℝ)
  have hl (x) : ∃ v, ∀ᶠ y in nhds x, v ∈ U y := by
    obtain ⟨v,hv⟩ := hp x
    refine ⟨v, ?_⟩
    apply (isOpen_lt ((input B v).continuous.dist f.continuous) continuous_const).mem_nhds
    change dist (Matrix.toEuclideanLin (B x) v) (f x) < ε
    rwa [hv, dist_self]
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local_const hc hl
  refine ⟨_, ⟨g,rfl⟩, ?_⟩
  rw [dist_comm]
  exact (ContinuousMap.dist_lt_iff hε).mpr hg

theorem act_sub (A B : C(X,Mat K n m)) (f : C(X,Vec K m)) :
    act (A-B) f = act A f - act B f :=
  map_sub (actOn f) A B

/-- An eigenfunctional is determined by the values on the spectral fibre. -/
theorem eigen_eqOn {ι : K →+* ℂ} {A : C(X,Mat K n n)} {D : C(X,Mat ℂ n n)}
    (hD : ∀ x, D x = (A x).map ι) {ℓ : ProfileDual X n} {z : ℂ}
    (he : ∀ f, ℓ (act D f) = z * ℓ f) {f g : C(X,Vec ℂ n)}
    (hfg : EqOn f g (fiber ι A z)) : ℓ f = ℓ g := by
  let H := D - z • (1 : C(X, Mat ℂ n n))
  have hp (x : X) : (f-g) x ∈ LinearMap.range (Matrix.toEuclideanLin (H x)) := by
    by_cases hx : x ∈ fiber ι A z
    · rw [ContinuousMap.sub_apply f g, hfg hx, sub_self]
      exact Submodule.zero_mem _
    · change ¬(operator ι A x).HasEigenvalue z at hx
      rw [Module.End.hasEigenvalue_iff, not_not, Module.End.eigenspace_def] at hx
      have hs := LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hx)
      have hh : Matrix.toEuclideanLin (H x) = operator ι A x - z • 1 := by
        rw [show H = _ from rfl, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, map_sub, map_smul, hD, Matrix.toEuclideanLin, Matrix.toLpLin_one]
        rfl
      rw [hh]
      exact hs _
  have hzero : Set.range (act H) ⊆ {e | ℓ e = 0} := by
    rintro _ ⟨e,rfl⟩
    change ℓ (act H e) = 0
    rw [show H = D - z • 1 from rfl, act_sub, act_smul, act_one, map_sub, he, map_smul,
      smul_eq_mul, sub_self]
  have hn : ℓ (f-g) = 0 := closure_minimal hzero (isClosed_eq ℓ.continuous continuous_const)
    (mem_closure_act H (f-g) hp)
  rwa [map_sub, sub_eq_zero] at hn

omit [CompactSpace X] in
theorem finite_coordinates (s : Finset X) :
    ∃ g : X → Fin n → C(X,Vec K n), ∀ x ∈ s, ∀ j,
      g x j x = EuclideanSpace.single j 1 ∧ ∀ y ∈ s, y ≠ x → g x j y = 0 := by
  have h (x : X) (j : Fin n) :
      ∃ f : C(X,Vec K n), x ∈ s → f x = EuclideanSpace.single j 1 ∧
        ∀ y ∈ s, y ≠ x → f y = 0 := by
    by_cases hx : x ∈ s
    · obtain ⟨f,hf,hg⟩ := supported_at s ⟨x,hx⟩ (EuclideanSpace.single j (1:K))
      exact ⟨f,fun _ => ⟨hf, fun y hy hyx => hg ⟨y,hy⟩ (fun he => hyx (congrArg Subtype.val he))⟩⟩
    · exact ⟨0,fun hh => (hx hh).elim⟩
  choose g hg using h
  exact ⟨g,fun x hx j => hg x j hx⟩

/-- Every eigenfunctional has the representation of (1.4) if the fibre is finite. -/
theorem eigen_mem_leftRows {ι : K →+* ℂ} {A : C(X,Mat K n n)} {D : C(X,Mat ℂ n n)}
    (hD : ∀ x, D x = (A x).map ι) {ℓ : ProfileDual X n} {z : ℂ}
    (he : ∀ f, ℓ (act D f) = z * ℓ f) (hf : (fiber ι A z).Finite) :
    ℓ ∈ leftRows ι A z := by
  let s := hf.toFinset
  obtain ⟨g,hg⟩ := finite_coordinates (K := ℂ) (n := n) s
  let b := fun x j => ℓ (g x j)
  have hv (f : C(X, Vec ℂ n)) : ℓ f = ∑ x ∈ s, b x ⬝ᵥ (f x).ofLp := by
    let G := ∑ x ∈ s, ∑ j, f x j • g x j
    have heq : EqOn f G (fiber ι A z) := by
      intro x hx
      have hxs := hf.mem_toFinset.mpr hx
      unfold G
      rw [ContinuousMap.sum_apply, Finset.sum_eq_single_of_mem x hxs, ContinuousMap.sum_apply]
      · simp only [ContinuousMap.smul_apply, (hg x hxs _).1, vec_sum]
      · intro y hy hne
        rw [ContinuousMap.sum_apply]
        exact Finset.sum_eq_zero fun j _ => by
          rw [ContinuousMap.smul_apply, (hg y hy j).2 _ hxs (Ne.symm hne), smul_zero]
    rw [eigen_eqOn hD he heq]
    simp only [G, map_sum, map_smul, smul_eq_mul, dotProduct, b]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨hf,b,fun x hx => ?_,hv⟩
  have hxs := hf.mem_toFinset.mpr hx
  funext j
  have h := he (g x j)
  rw [hv (act D _), Finset.sum_eq_single_of_mem x hxs] at h
  · rw [act_apply, (hg x hxs j).1, hD] at h
    change b x ⬝ᵥ (A x).map ι *ᵥ Pi.single j 1 = _ at h
    rw [Matrix.dotProduct_mulVec, dotProduct_single_one] at h
    exact h
  · intro y hy hne
    rw [act_apply, (hg x hxs j).2 _ hy hne, map_zero]
    exact dotProduct_zero _

end Ensemble

