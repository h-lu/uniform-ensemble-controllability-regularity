module

public import Ens.CoordinatesTest
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Dual coordinates for each finite family of retained rows. -/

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

theorem scalars_sum {a : Scalars m} : ∑ i, a i • (Pi.single i 1 : Scalars m) = a := by
  ext i
  simp [Pi.single_apply]

theorem dual_scalars {φ : Dual ℂ (Scalars m)} (a : Scalars m) :
    φ a = ∑ i, φ (Pi.single i 1) * a i := by
  conv_lhs => rw [← scalars_sum (a := a)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem onto_of_eval {E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : E →ₗ[ℂ] Scalars k)
    (h : ∀ a : Scalars k, (∀ v, ∑ i, a i * q v i = 0) → ∀ i, a i = 0) :
    Function.Surjective q := by
  rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro φ hφ
  have hh := h (fun i => φ (Pi.single i 1)) (fun v => by
    rw [← dual_scalars]
    exact DFunLike.congr_fun hφ v)
  apply LinearMap.ext
  intro a
  rw [dual_scalars]
  exact Finset.sum_eq_zero (fun i _ => by rw [hh,zero_mul])

theorem onto_of_basis {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (f : F →ₗ[ℂ] (E → ℂ)) (hf : Function.Injective f)
    (b : Basis (Fin k) ℂ F) (q : E →ₗ[ℂ] Scalars k) (he : ∀ v i, q v i = f (b i) v) :
    Function.Surjective q := by
  refine onto_of_eval q fun a ha => Fintype.linearIndependent_iff.mp b.linearIndependent a ?_
  apply hf
  rw [map_sum,map_zero]
  funext v
  rw [Finset.sum_apply]
  simpa only [he,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using ha v

theorem basic_onto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Submodule ℂ (E →L[ℂ] ℂ)} (b : Basis (Fin k) ℂ W) :
    Function.Surjective (ContinuousLinearMap.pi (fun i => (b i).val)) := by
  let f : W →ₗ[ℂ] (E → ℂ) := ⟨⟨fun u => u.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (ContinuousLinearMap.ext fun v => congrFun h v)
  refine onto_of_basis (F := W) (E := E) f hf b (ContinuousLinearMap.pi (fun i => (b i).val)).toLinearMap ?_
  intro v i
  rfl

theorem row_basis (h : Module.Finite ℂ (rowAt D Γ z)) (hd : width D Γ z = k) :
    ∃ b : Basis (Fin k) ℂ (rowAt D Γ z),
      Function.Surjective (ContinuousLinearMap.pi (fun i => (b i).val)) := by
  let b := finBasisOfFinrankEq ℂ (rowAt D Γ z) hd
  exact ⟨b,basic_onto (E := C(X,V n)) (W := rowAt D Γ z) b⟩

theorem exists_stiff (h : Module.Finite ℂ (rowAt D Γ z)) (hd : width D Γ z = m) :
    ∃ B : Tuple X n m, ∃ M > 0, z ∈ stiff D B M := by
  obtain ⟨b,hb⟩ := row_basis h hd
  choose B hB using fun j => hb (Pi.single j 1)
  let M := ∑ i, ‖(b i).val‖
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg (b i).val
  refine ⟨B,M+1,by positivity,(stiff_iff (by positivity)).mpr fun j => ?_⟩
  refine ⟨(b j).val,le_add_of_le_of_nonneg ?_ zero_le_one,row_eigen (b j).property,fun i => ?_⟩
  · exact Finset.single_le_sum (f := fun i => ‖(b i).val‖)
      (fun i _ => norm_nonneg (b i).val) (Finset.mem_univ _)
  · simpa [Pi.single_apply] using congrFun (hB i) j

structure Coords (D : C(X,Square n)) (Γ : Set (X × ℂ)) (z : ℂ)
    (q : C(X,V n) →L[ℂ] Scalars k) : Prop where
  onto : Function.Surjective q
  zero : ∀ f, q f = 0 ↔ f ∈ slice D Γ z 1

theorem exists_coords (h : Module.Finite ℂ (rowAt D Γ z)) (hd : width D Γ z = k) :
    ∃ q : C(X,V n) →L[ℂ] Scalars k, Coords D Γ z q := by
  obtain ⟨b,hb⟩ := row_basis h hd
  refine ⟨ContinuousLinearMap.pi (fun i => (b i).val),hb,fun f => ?_⟩
  constructor
  · intro hz
    apply slice_iff.mpr
    intro ℓ hℓ
    let p : rowAt D Γ z := ⟨ℓ,hℓ⟩
    have he : ℓ = ∑ i, (b.repr p) i • (b i).val := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr p).symm
    rw [he,sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [smul_apply,show (b i).val f = 0 from congrFun hz i,smul_zero]
  · intro hf
    exact funext fun i => (b i).property f hf


theorem RankAt.onto (hr : RankAt D Γ z B) {q : C(X,V n) →L[ℂ] Scalars k} (hq : Coords D Γ z q) :
    ∀ w, ∃ a, q (mix B a) = w := by
  change Function.Surjective (q.toLinearMap.comp (mix B))
  rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro φ hφ
  let p := φ.toContinuousLinearMap.comp q
  have hp : p ∈ rowAt D Γ z := by
    intro f hf
    change φ (q f) = 0
    rw [(hq.zero f).mpr hf,map_zero]
  have he : p = 0 := hr _ hp fun i => by
    change φ (q (B i)) = 0
    rw [← mix_single B i]
    exact DFunLike.congr_fun hφ _
  apply LinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := hq.onto v
  exact DFunLike.congr_fun he f

theorem RankAt.mod_one (hr : RankAt D Γ z B) (h : Module.Finite ℂ (rowAt D Γ z))
    (f : C(X,V n)) : ∃ a, f - mix B a ∈ slice D Γ z 1 := by
  obtain ⟨q,hq⟩ := exists_coords h rfl
  obtain ⟨a,ha⟩ := hr.onto hq (q f)
  exact ⟨a,(hq.zero _).mp (by rw [map_sub,ha,sub_self])⟩

end Primary
end Ensemble
