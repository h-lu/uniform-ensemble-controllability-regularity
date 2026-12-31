module

public import Ens.Planar

/-! Saturated fibres and coordinate functionals. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Module

variable [CompactSpace X]
variable {D : C(X, Mat ℂ n n)} {B : C(X, Mat ℂ n m)} {z : ℂ} {j : Fin m}
  {ℓ : ProfileDual X n}

theorem Extracts.ne_zero (he : Extracts D B j z ℓ) : ℓ ≠ 0 := by
  intro h
  have hj := he.column j
  simp [h] at hj

theorem eigen_norm_le (he : ∀ f, ℓ (act D f) = z * ℓ f) (hn : ℓ ≠ 0) :
    ‖z‖ ≤ ‖act D‖ := by
  have heq : ℓ.comp (act D) = z • ℓ := ContinuousLinearMap.ext he
  have h := ℓ.opNorm_comp_le (act D)
  rw [heq, norm_smul, mul_comm ‖ℓ‖] at h
  have hp := (norm_pos_iff (a := ℓ)).mpr hn
  exact le_of_mul_le_mul_right h hp

variable (ι : K →+* ℂ) (A : C(X, Mat K n n))

theorem saturated_test_surj (hj : JointAt ι A B z) (hd : multiplicity ι A z = m) :
    ∀ w, ∃ ℓ ∈ leftRows ι A z, testInput B ℓ = w := by
  obtain ⟨hf,hinj⟩ := hj
  rw [leftRows_eq_range ι A z hf] at hinj ⊢
  let S := rowSubspace ι A z hf
  let L := (testInput B).comp S.subtype
  have hL : Function.Injective L := fun a b hab => Subtype.ext (hinj a.property b.property hab)
  have hr : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hL, finrank_pi, Fintype.card_fin]
    exact ENat.natCast_inj.mp ((rowSubspace_dim ι A z hf).trans hd)
  intro w
  obtain ⟨ℓ,hℓ⟩ := LinearMap.range_eq_top.mp hr w
  exact ⟨ℓ.val,ℓ.property,hℓ⟩

theorem saturated_of_surj (hj : JointAt ι A B z)
    (h : ∀ w, ∃ ℓ ∈ leftRows ι A z, testInput B ℓ = w) :
    multiplicity ι A z = m := by
  refine le_antisymm (jointAt_bound ι A hj) ?_
  let S := rowSubspace ι A z hj.1
  let L := (testInput B).comp S.subtype
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨ℓ,hℓ,he⟩ := h w
    rw [leftRows_eq_range ι A z hj.1] at hℓ
    exact ⟨⟨ℓ,hℓ⟩,he⟩
  let _ : Module.Finite ℂ S := Module.Finite.range (rowSum ι A z hj.1.toFinset)
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_pi, Fintype.card_fin] at hle
  rw [← rowSubspace_dim ι A z hj.1]
  exact ENat.natCast_le_natCast.mpr hle

omit [CompactSpace X] in
theorem spectral_of_multiplicity_pos (h : 0 < multiplicity ι A z) : z ∈ spectralSet ι A := by
  by_contra hne
  have he : fiber ι A z = ∅ := not_nonempty_iff_eq_empty.mp hne
  unfold multiplicity at h
  simp [he] at h

section
variable (hD : ∀ x, D x = (A x).map ι) (hc : Controllable D B)
include hD hc

theorem saturated_extracts (hm : multiplicity ι A z = m) (j : Fin m) :
    ∃ ℓ ∈ leftRows ι A z, Extracts D B j z ℓ := by
  obtain ⟨ℓ,hℓ,he⟩ := saturated_test_surj ι A (joint_of_controllable ι A hD hc z) hm
    (fun i => if j = i then 1 else 0)
  exact ⟨ℓ,hℓ,extracts_of_eigen (leftRows_eigen ι A _ hD hℓ) (fun i => congrFun he i)⟩

theorem saturated_of_extracts (h : ∀ j, ∃ ℓ, Extracts D B j z ℓ) : multiplicity ι A z = m := by
  choose l hl using h
  have hj := joint_of_controllable ι A hD hc z
  apply saturated_of_surj ι A hj
  intro w
  refine ⟨∑ j, w j • l j, ?_, ?_⟩
  · rw [leftRows_eq_range ι A z hj.1]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact (leftRows_eq_range ι A z hj.1).subset (eigen_mem_leftRows hD ((hl j).eigen hc) hj.1)
  · funext i
    change (∑ j, w j • l j) (column B i) = _
    simp [sum_apply, smul_apply, fun j => (hl j).column i]

theorem saturated_eval_cover (hm : multiplicity ι A z = m) (j : Fin m) :
    ∃ k : ℕ, z ∈ evalSet D B j k := by
  obtain ⟨ℓ,_,he⟩ := saturated_extracts ι A hD hc hm j
  obtain ⟨k,hk⟩ := exists_nat_ge ‖ℓ‖
  exact ⟨k, (evalSet_iff _ _ _ (by positivity : 0 ≤ (k : ℝ)) _).mpr ⟨ℓ,hk,he⟩⟩

end
end Ensemble

