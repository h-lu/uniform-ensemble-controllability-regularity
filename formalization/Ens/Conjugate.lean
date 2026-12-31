module

public import Ens.Shear

/-! Continuous conjugacy of the full profile spaces and regularity of the transformed drift. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

theorem HClass.entry {f : Vec ℝ 2 → Mat K n m} (h : HClass s α f) (i j) :
    HClass s α (fun x => f x i j) :=
  h.comp_outer (g := (Matrix.entryLinearMap ℝ K i j).toContinuousLinearMap)
    (fun _ => (LinearMap.toContinuousLinearMap _).contDiff.contDiffAt)

theorem HClass.mat_mul {f : Vec ℝ 2 → Mat K n m} {g : Vec ℝ 2 → Mat K m l}
    (hf : HClass s α f) (hg : HClass s α g) :
    HClass s α (fun x => f x * g x) := by
  refine hClass_matrix hf.exp fun i j => ?_
  simp only [Matrix.mul_apply]
  exact HClass.finite_sum hf.exp _ fun k =>
    HClass.bilinear (ContinuousLinearMap.mul ℝ K) (hf.entry i k) (hg.entry k j)

theorem HClass.sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    (hf : HClass s α f) (hg : HClass s α g) :
    HClass s α (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.comp_outer (g := fun x => -x) (fun _ => by fun_prop))

variable [CompactSpace X] {A A' U V : C(X,Mat K n n)} {B B' : C(X,Mat K n m)}

theorem conjugate_orbit (hUV : U * V = 1) (hA : A' = V * A * U)
    (hB : ∀ x, B' x = V x * B x) (k : ℕ) (w : Vec K m) :
    act V (orbit A B k w) = orbit A' B' k w := by
  induction k with
  | zero =>
    simp only [orbit,pow_zero,act_one]
    ext x : 1
    simp only [act_apply,input_apply,hB,Matrix.toEuclideanLin,Matrix.toLpLin_mul 2 2 2,
      LinearMap.comp_apply]
  | succ k ih =>
    rw [orbit_succ,orbit_succ,← ih,← act_mul,← act_mul A' V,hA,
      mul_assoc (V*A) U V,hUV,mul_one]

theorem conjugate_control (hUV : U * V = 1) (hVU : V * U = 1) (hA : A' = V * A * U)
    (hB : ∀ x, B' x = V x * B x) (h : Controllable A B) : Controllable A' B' := by
  have hd : DenseRange (act V) := Function.Surjective.denseRange fun f =>
    ⟨act U f,by rw [← act_mul,hVU,act_one]⟩
  have hg := hd.comp ((controllable_iff_generate _ _).mp h) (act V).continuous
  refine (controllable_iff_dense _ _).mpr (hg.mono ?_)
  rintro _ ⟨p,rfl⟩
  change act V (generate A B p) ∈ krylov A' B'
  have hs : krylov A B ≤ (krylov A' B').comap (act V).toLinearMap := by
    refine (krylov_le_iff _ _).2 fun k w => ?_
    change act V (orbit A B k w) ∈ krylov A' B'
    rw [conjugate_orbit hUV hA hB]
    exact orbit_mem _ _ _ _
  exact hs (generate_mem _ _ p)

end Ensemble

