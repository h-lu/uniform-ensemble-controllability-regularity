module

public import Ens.Polynomial
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Bounded point evaluations of single polynomial coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Polynomial

/-- Factor a coefficient estimate through a possibly noninjective parametrization. -/
theorem factor_bounded {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (F : V →ₗ[ℂ] E) (G : V →ₗ[ℂ] ℂ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ v, ‖G v‖ ≤ M * ‖F v‖) :
    ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ M ∧ ∀ v, L (F v) = G v := by
  have he {v w : V} (hvw : F v = F w) : G v = G w := by
    have hh := h (v-w)
    rw [map_sub, map_sub, hvw, sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have hc (x : LinearMap.range F) : ∃ v, F v = x := x.property
  choose c hfc using hc
  let g : LinearMap.range F →ₗ[ℂ] ℂ :=
    { toFun := fun x => G (c x)
      map_add' := fun x y => by
        rw [← map_add]
        exact he (by rw [hfc, map_add, hfc, hfc]; rfl)
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← map_smul]
        exact he (by rw [hfc, map_smul, hfc]; rfl) }
  have hg (x : LinearMap.range F) : ‖g x‖ ≤ M * ‖x‖ := by
    change ‖G (c x)‖ ≤ M * ‖(x : E)‖
    exact (h _).trans_eq (by rw [hfc])
  obtain ⟨L,hL,hLn⟩ := exists_extension_norm_eq _ (g.mkContinuous M hg)
  refine ⟨L, hLn.trans_le (g.mkContinuous_norm_le hM hg), fun v => ?_⟩
  exact (hL ⟨F v,v,rfl⟩).trans (he (hfc _))

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X] (D : C(X, Mat ℂ n n)) (B : C(X, Mat ℂ n m)) (j : Fin m)

/-- Where the j-th polynomial coordinate is bounded with constant M. -/
def evalSet (M : ℝ) : Set ℂ :=
  {z | ∀ p, ‖(p j : Polynomial ℂ).eval z‖ ≤ M * ‖generate D B p‖}

/-- Functional extracting a polynomial coordinate. -/
def Extracts (z : ℂ) (ℓ : ProfileDual X n) : Prop :=
  ∀ p, ℓ (generate D B p) = (p j).eval z

theorem evalSet_closed (M : ℝ) : IsClosed (evalSet D B j M) := by
  simp only [evalSet, ofPred_forall]
  exact isClosed_iInter fun p => isClosed_le (Polynomial.differentiable (p j)).continuous.norm continuous_const

theorem evalSet_bound (M : ℝ) : Bornology.IsBounded (evalSet D B j M) := by
  apply (Metric.isBounded_closedBall (x := (0:ℂ))
    (r := M * ‖generate D B (Pi.single j Polynomial.X)‖)).subset
  intro z hz
  simpa [Metric.mem_closedBall] using hz (Pi.single j Polynomial.X)

theorem evalSet_iff {M : ℝ} (hM : 0 ≤ M) (z : ℂ) :
    z ∈ evalSet D B j M ↔ ∃ ℓ, ‖ℓ‖ ≤ M ∧ Extracts D B j z ℓ := by
  constructor
  · exact factor_bounded (generate D B) ((leval z).comp (LinearMap.proj j)) hM
  · rintro ⟨ℓ,hℓ,h⟩ p
    rw [← h p]
    exact (ℓ.le_opNorm _).trans (by gcongr)

variable {D B j} {z : ℂ} {ℓ : ProfileDual X n}

theorem Extracts.column (h : Extracts D B j z ℓ) (i : Fin m) :
    ℓ (Ensemble.column B i) = if j = i then 1 else 0 := by
  have he := h (Pi.single i 1)
  rw [generate_single, map_one, one_apply_eq_self] at he
  rw [he, Pi.single_apply]
  split <;> simp

theorem Extracts.eigen (h : Extracts D B j z ℓ) (hc : Controllable D B) :
    ∀ f, ℓ (act D f) = z * ℓ f := by
  have hd := (controllable_iff_generate D B).mp hc
  have he : EqOn (fun f => ℓ (act D f)) (fun f => z * ℓ f) (Set.range (generate D B)) := by
    rintro _ ⟨p,rfl⟩
    have hh : act D (generate D B p) = generate D B (fun i => Polynomial.X * p i) := by
      simp only [generate_apply, map_sum, map_mul, aeval_X, mul_apply_eq_comp]
    change ℓ (act D (generate D B p)) = z * ℓ (generate D B p)
    rw [hh, h _, h _, eval_mul, eval_X]
  exact congrFun (Continuous.ext_on hd (ℓ.continuous.comp (act D).continuous)
    (continuous_const.mul ℓ.continuous) he)

theorem extracts_of_eigen (he : ∀ f, ℓ (act D f) = z * ℓ f)
    (hj : ∀ i, ℓ (column B i) = if j = i then 1 else 0) : Extracts D B j z ℓ := by
  intro p
  rw [eigen_generate B he, Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hi
    simp [hj, Ne.symm hi]
  · simp

end Ensemble

