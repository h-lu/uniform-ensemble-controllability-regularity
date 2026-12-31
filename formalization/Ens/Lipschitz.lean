module

public import Ens.Saturated
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Compactness of the bounded Lipschitz tests and estimates from a positive level. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric
variable [CompactSpace X]

/-- The set of all tests in (1.5). -/
def BL (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ) : Set C(X,Vec ℂ n) :=
  {f | ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}

theorem compact_BL : IsCompact (BL X n) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have heq : ContinuousMap.toFun '' BL X n =
        (univ.pi fun _ : X => closedBall (0:Vec ℂ n) 1) ∩ {f | LipschitzWith 1 f} := by
      ext f
      constructor
      · rintro ⟨f,⟨hf,hf'⟩,rfl⟩
        refine ⟨fun x _ => ?_,hf'⟩
        simpa [Metric.mem_closedBall] using (f.norm_coe_le_norm x).trans hf
      · rintro ⟨hb,hf⟩
        refine ⟨⟨f,hf.continuous⟩,⟨?_,hf⟩,rfl⟩
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        simpa [Metric.mem_closedBall] using hb x (mem_univ _)
    rw [heq]
    exact (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).inter_right
      (isClosed_setOfPred_lipschitzWith _)
  · exact (LipschitzWith.uniformEquicontinuous _ 1 (fun f => f.property.2)).equicontinuous

theorem norm_unit_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (h : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

variable (ι : K →+* ℂ) (A : C(X, Mat K n n))

theorem separation_lower {z : ℂ} {η : ℝ}
    (h : ENNReal.ofReal η ≤ separation ι A z)
    {ℓ : ProfileDual X n} (hℓ : ℓ ∈ leftRows ι A z) (hn : ℓ ≠ 0) (hp : 0 < η) :
    ∃ f ∈ BL X n, η/2 * ‖ℓ‖ < ‖ℓ f‖ := by
  have hnorm := (norm_pos_iff (a := ℓ)).mpr hn
  let L := ‖ℓ‖⁻¹ • ℓ
  have hl : L ∈ leftRows ι A z := by
    have hf : (fiber ι A z).Finite := Exists.fst hℓ
    rw [leftRows_eq_range ι A z hf] at hℓ ⊢
    exact Submodule.smul_of_tower_mem _ _ hℓ
  have hl1 : ‖L‖ = 1 := norm_unit_scale (v := ℓ) hn
  have ht : ENNReal.ofReal (η/2) < ENNReal.ofReal η :=
    (ENNReal.ofReal_lt_ofReal_iff hp).mpr (half_lt_self hp)
  unfold separation at h
  have he := (ht.trans_le h).trans_le (iInf_le _ ⟨L,hl,hl1⟩)
  obtain ⟨⟨f,hf⟩,he'⟩ := lt_iSup_iff.mp he
  change ENNReal.ofReal _ < ‖L f‖ₑ at he'
  rw [← ofReal_norm] at he'
  have he'' := lt_of_not_ge fun hle => he'.not_ge (ENNReal.ofReal_le_ofReal hle)
  change η / 2 < ‖‖ℓ‖⁻¹ • ℓ f‖ at he''
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le),
    ← div_eq_inv_mul] at he''
  exact ⟨f,hf,(lt_div_iff₀ hnorm).mp he''⟩

theorem finite_BL_approx {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)}
    (hc : Controllable D B) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (Fin m → Polynomial ℂ), ∀ f ∈ BL X n,
      ∃ p ∈ t, ‖f - generate D B p‖ < ε := by
  let U := fun p => ball (generate D B p) ε
  have h : BL X n ⊆ ⋃ p, U p := by
    intro f _
    obtain ⟨g,⟨p,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp
      ((controllable_iff_generate D B).mp hc f) ε hε
    exact mem_iUnion.mpr ⟨p,hp⟩
  obtain ⟨t,ht⟩ := compact_BL.elim_finite_subcover U (fun _ => isOpen_ball) h
  refine ⟨t, fun f hf => ?_⟩
  obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (ht hf)
  exact ⟨p,hp,by rwa [← dist_eq_norm]⟩

end Ensemble

