module

public import Ens.BumpTest

/-! Compact lower bounds for constant coefficient extraction at one spectral value. -/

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

abbrev Scalars (m : ℕ) := Fin m → ℂ

def mix (B : Tuple X n m) : Scalars m →ₗ[ℂ] C(X,V n) where
  toFun a := ∑ i, a i • B i
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul (a i) (b i) (B i)
  map_smul' _ _ := by simp [Finset.smul_sum,mul_smul]

omit [CompactSpace X] in
theorem mix_apply (B : Tuple X n m) (a : Scalars m) : mix B a = ∑ i, a i • B i := rfl

omit [CompactSpace X] in
theorem mix_single (B : Tuple X n m) (j) : mix B (Pi.single j 1) = B j := by
  rw [mix_apply,Finset.sum_eq_single j,Pi.single_eq_same,one_smul]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    exact zero_smul ℂ (B i)
  · simp

omit [CompactSpace X] in
theorem mix_sub (B C : Tuple X n m) (a) : mix (B-C) a = mix B a - mix C a := by
  simp [mix_apply,smul_sub,Finset.sum_sub_distrib]

omit [CompactSpace X] in
theorem star_mix (B : Tuple X n m) (a) : star (mix B a) = mix (star B) (star a) := by
  simp [mix_apply,star_sum,star_smul]

theorem star_move (h : RealDrift ρ D) (hr : ρ) (z) (f : C(X,V n)) :
    star (move D z f) = move D (conj z) (star f) := by
  apply ContinuousMap.ext
  intro x
  exact star_shift (h hr x) z (f x)

theorem mix_bound (B : Tuple X n m) (a) : ‖mix B a‖ ≤ m * (‖a‖ * ‖B‖) := by
  calc
    _ ≤ ∑ i, ‖a i • B i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖a‖ * ‖B‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      gcongr <;> exact norm_le_pi_norm _ _
    _ = _ := by simp

theorem mix_cont {Y : Type*} [TopologicalSpace Y] {C : Y → Tuple X n m} {a : Y → Scalars m}
    (hC : Continuous C) (ha : Continuous a) : Continuous (fun y => mix (C y) (a y)) :=
  continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).comp ha).smul
    ((continuous_apply i).comp hC)

def stiff (D : C(X,Square n)) (B : Tuple X n m) (M : ℝ) : Set ℂ :=
  {z | ∀ (a : Scalars m) (f : C(X,V n)) i, ‖a i‖ ≤ M * ‖mix B a + move D z f‖}

theorem stiff_closed (D : C(X,Square n)) (B : Tuple X n m) (M : ℝ) :
    IsClosed (stiff D B M) := by
  simp only [stiff,ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun f =>
    isClosed_iInter fun i => isClosed_le continuous_const ?_
  change Continuous fun z : ℂ => M * ‖mix B a + (act D f - z • f)‖
  fun_prop

def Reads (D : C(X,Square n)) (B : Tuple X n m) (z) (j : Fin m) (ℓ : ProfileDual X n) :=
  (∀ f, ℓ (act D f) = z * ℓ f) ∧ ∀ i, ℓ (B i) = if j = i then 1 else 0

theorem Reads.mix_move {j : Fin m} (h : Reads D B z j ℓ) (a : Scalars m) (f : C(X,V n)) :
    ℓ (mix B a + move D z f) = a j := by
  change ℓ (mix B a + (act D f - z • f)) = _
  simp [mix_apply,map_sum,map_smul,h.1,h.2]

theorem stiff_iff (hm : 0 ≤ M) :
    z ∈ stiff D B M ↔ ∀ j, ∃ ℓ, ‖ℓ‖ ≤ M ∧ Reads D B z j ℓ := by
  constructor
  · intro h j
    let F := (mix B).coprod (move D z).toLinearMap
    let G := (LinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).comp
      (LinearMap.fst ℂ (Scalars m) C(X,V n))
    obtain ⟨ℓ,hℓ,he⟩ := factor_bounded F G hm (fun p => h p.1 p.2 j)
    refine ⟨ℓ,hℓ,fun f => ?_,fun i => ?_⟩
    · have e : ℓ (mix B 0 + (act D f - z • f)) = 0 := he (0,f)
      simpa [map_smul,sub_eq_zero] using e
    · have e : ℓ (mix B (Pi.single i 1) + move D z 0) =
          (Pi.single i (1:ℂ) : Scalars m) j := he (Pi.single i 1,0)
      simpa [mix_single,Pi.single_apply] using e
  · intro h a f j
    obtain ⟨ℓ,hℓ,he⟩ := h j
    rw [← he.mix_move a f]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))

theorem stiff_compact (D : C(X,Square n)) (B : Tuple X n m) (hn : 0 < m) (hm : 0 ≤ M) :
    IsCompact (stiff D B M) := by
  refine (isCompact_closedBall 0 ‖act D‖).of_isClosed_subset (stiff_closed _ _ _) ?_
  intro z hz
  obtain ⟨ℓ,_,h⟩ := (stiff_iff hm).mp hz ⟨0,hn⟩
  apply mem_closedBall_zero_iff.mpr
  apply eigen_norm_le h.1
  intro he
  have hi := h.2 ⟨0,hn⟩
  simp [he] at hi

theorem stiff_sym (hd : RealDrift ρ D) (hb : Fixed ρ _ B) (M) : SymSet ρ (stiff D B M) := by
  intro hr z hz a f i
  have h := hz (star a) (star f) i
  rw [← hb hr,← star_mix,← show star (move D (conj z) f) = move D z (star f) from
    by rw [star_move hd hr,starRingEnd_apply,starRingEnd_apply,star_star],
    ← star_add (mix B a) (move D (conj z) f),norm_star (mix B a + move D (conj z) f),
    Pi.star_apply,norm_star] at h
  exact h

