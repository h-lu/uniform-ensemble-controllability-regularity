module

public import Ens.Rotate

/-! Affine reparametrization of a polynomial vector and continuous evaluation on profiles. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Polynomial Filter Topology

def movePoly (t : K × K) (p : Polynomial K) : Polynomial K :=
  p.comp ((Polynomial.X - C t.1) * C t.2⁻¹)

@[simp] theorem movePoly_id (p : Polynomial K) : movePoly (0,1) p = p := by
  simp [movePoly]

theorem movePoly_ne_zero {t : K × K} (ht : t.2 ≠ 0) {p : Polynomial K} (hp : p ≠ 0) :
    movePoly t p ≠ 0 := by
  intro he
  have h := congrArg (fun q : Polynomial K => q.comp (Polynomial.X * C t.2 + C t.1)) he
  simp only [movePoly, comp_assoc, mul_comp, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one,
    mul_one, comp_X, zero_comp] at h
  exact hp h

theorem movePoly_roots (ι : K →+* ℂ) {t : K × K} (ht : t.2 ≠ 0)
    {p : Polynomial K} (hp : p ≠ 0) {z : ℂ} (hz : z ∈ ((movePoly t p).map ι).roots) :
    ∃ w ∈ (p.map ι).roots, z = rootMotion ι w t := by
  have hn := (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have h := (mem_roots ((Polynomial.map_ne_zero_iff ι.injective).mpr
    (movePoly_ne_zero ht hp))).mp hz
  rw [IsRoot.def,movePoly,Polynomial.map_comp,eval_comp,Polynomial.map_mul,Polynomial.map_sub,
    map_X,map_C,map_C,eval_mul,eval_sub,eval_X,eval_C,eval_C,map_inv₀] at h
  refine ⟨_,(mem_roots hn).mpr h,?_⟩
  have hi : ι t.2 ≠ 0 := fun he => ht (ι.injective (he.trans (map_zero ι).symm))
  rw [rootMotion, mul_comm (ι t.2), mul_assoc, inv_mul_cancel₀ hi, mul_one]
  ring

variable [CompactSpace X]
variable (A : C(X,Mat K n n)) (B : C(X,Mat K n m))

theorem continuous_generate_columns (p : Fin m → Polynomial K) :
    Continuous fun b : Fin m → C(X,Vec K n) => generate A (ofColumns b) p := by
  simp only [generate_apply, column_ofColumns]
  exact continuous_finsetSum _ fun i _ => (aeval (act A) (p i)).continuous.comp (continuous_apply i)

private theorem cont_affine {T : Type*} [NormedRing T] [NormedAlgebra K T] (x : T) :
    ContinuousAt (fun t : K × K => (x - algebraMap K T t.1) * algebraMap K T t.2⁻¹) (0,1) := by
  have ha := continuous_algebraMap K T
  exact (continuousAt_const.sub (ha.comp continuous_fst).continuousAt).mul
    (ha.continuousAt.comp (continuous_snd.continuousAt.inv₀ one_ne_zero))

theorem continuousAt_generate_move (p : Fin m → Polynomial K) :
    ContinuousAt (fun t : K × K => generate A B (movePoly t ∘ p)) (0,1) := by
  let F := fun L : C(X,Vec K n) →L[K] C(X,Vec K n) =>
    ∑ i, aeval L (p i) (column B i)
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    (p i).continuous_aeval.clm_apply continuous_const
  let a := algebraMap K (C(X,Vec K n) →L[K] C(X,Vec K n))
  have hL : ContinuousAt (fun t : K × K => (act A - a t.1) * a t.2⁻¹) (0,1) :=
    cont_affine (K := K) (act A)
  simp only [generate_apply, Function.comp_apply, movePoly, aeval_comp, map_mul, map_sub,
    aeval_X, aeval_C]
  exact hF.continuousAt.comp hL

/-- It suffices to approximate by polynomial vectors with nonzero j-th coordinate
whose finitely many roots do not have all coordinate evaluations. -/
theorem generic_poly_dense {ι : K →+* ℂ} (hι : Continuous ι)
    {D : C(X,Mat ℂ n n)} {U : C(X,Mat ℂ n m)}
    (hc : Controllable A B) (hm : MovesRoots D U ι) (j : Fin m) :
    Dense {f | ∃ p : Fin m → Polynomial K, f = generate A B p ∧ p j ≠ 0 ∧
      ∀ z ∈ ((p j).map ι).roots, ¬fullEvaluation D U z} := by
  let S := {f | ∃ p : Fin m → Polynomial K, f = generate A B p ∧ p j ≠ 0 ∧
      ∀ z ∈ ((p j).map ι).roots, ¬fullEvaluation D U z}
  have hmove (p : Fin m → Polynomial K) (hp : p j ≠ 0) : generate A B p ∈ closure S := by
    have hd := root_motion_dense D U hι hm ((p j).map ι).roots.toFinset
    have hfr := mem_closure_iff_frequently.mp (hd (0,1))
    have hn : ∀ᶠ t : K × K in 𝓝 (0,1), t.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne one_ne_zero
    have ht := (continuousAt_generate_move A B p).tendsto
    have hid : movePoly ((0,1) : K × K) ∘ p = p := by ext1; simp
    rw [hid] at ht
    apply isClosed_closure.mem_of_frequently_of_tendsto _ ht
    refine (hfr.and_eventually hn).mono ?_
    rintro t ⟨havoid,ht⟩
    refine subset_closure ⟨_,rfl, movePoly_ne_zero ht hp, ?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := movePoly_roots ι ht hp hz
    exact havoid w (Multiset.mem_toFinset.mpr hw)
  intro f
  refine ((controllable_iff_generate A B).mp hc).induction_on (p := fun e => e ∈ closure S) f isClosed_closure ?_
  intro p
  by_cases hp : p j = 0
  · let P := fun c : K => p + Pi.single j (C c)
    let F := fun c : K => generate A B p + c • column B j
    have hcont : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (generate A B p)) := by
      have hh : F 0 = generate A B p := by
        dsimp [F]
        exact (congrArg (generate A B p + ·) (zero_smul K (column B j))).trans (add_zero _)
      exact hh ▸ hcont.continuousWithinAt
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hne : c ≠ 0 := hc
    have he : F c = generate A B (P c) := by
      simp only [F,P,map_add,generate_single,aeval_C,ContinuousLinearMap.algebraMap_apply]
    rw [he]
    exact hmove _ (by simp [P,hp,hne])
  · exact hmove p hp

end Ensemble

