module

public import Ens.ColumnsBasis

/-! Passing between quotient matrices and columns over either field. -/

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

variable {u v : Col L m} {c : Jet L} {i : Fin m}

variable {F Z Y : Set ℂ} {U : ℂ → Col L m} {B₀ B₁ B₂ : Tuple X n m}

open Ensemble.Selection

variable {Y : Type*} [MetricSpace Y] {S H W : Set Y} {d : ℕ}
  {R : ColumnsBasis D Γ ρ z k} {J : Ground K ρ}

namespace Ground

variable (J : Ground K ρ)

def up (a : ListVec K m) : Scalars m := fun j => J.ofK (a j)
def down (a : Scalars m) : ListVec K m := fun j => J.back (a j)

theorem up_cont : Continuous (J.up (m := m)) :=
  continuous_pi fun _ => J.cont.comp (continuous_apply _)

theorem down_cont : Continuous (J.down (m := m)) :=
  continuous_pi fun _ => J.rev.comp (continuous_apply _)

@[simp] theorem up_zero : J.up (0 : ListVec K m) = 0 := by ext; simp [up]

theorem up_ne {a : ListVec K m} : J.up a ≠ 0 ↔ a ≠ 0 := by
  simp [up,Function.ne_iff]

theorem up_smul (c : K) (a : ListVec K m) : J.up (c • a) = J.ofK c • J.up a :=
  funext fun _ => map_mul _ _ _

theorem up_down {a : Scalars m} (ha : Fixed ρ _ a) : J.up (J.down a) = a :=
  funext fun i => J.roundtrip _ (fun h => congrFun (ha h) i)

theorem up_fixed (a : ListVec K m) : Fixed ρ _ (J.up a) :=
  fun hr => funext fun _ => J.fixed _ hr

end Ground

namespace ColumnsBasis
variable (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)

def matrix (B : Tuple X n m) : Rect K k m := fun i j => J.back (R.q (B j) i)

omit [CompactSpace X] in
theorem matrix_cont : Continuous (R.matrix J (m := m)) := by
  refine continuous_pi fun i => continuous_pi fun j =>
    J.rev.comp ((continuous_apply i).comp (R.q.continuous.comp (continuous_apply j)))

omit [CompactSpace X] in
theorem matrix_eval (hB : Fixed ρ _ B) (i j) :
    J.ofK (R.matrix J B i j) = R.q (B j) i :=
  J.roundtrip _ (fun h => congrFun (R.real _ (fun h' => congrFun (hB h') j) h) i)

omit [CompactSpace X] in
theorem matrix_mix (hB : Fixed ρ _ B) (a : ListVec K m) :
    J.up (mult (R.matrix J B) a) = R.q (mix B (J.up a)) := by
  rw [mix_apply,map_sum]
  funext i
  simp only [Ground.up,mult_apply,map_sum,map_mul,Finset.sum_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,R.matrix_eval J hB]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem rank (hB : Fixed ρ _ B) (ha : R.matrix J B ∈ full K k m) :
    RankAt D Γ z B := by
  intro ℓ hℓ hi
  apply zero_of_fixed ρ
  intro g hg
  obtain ⟨a,ha⟩ := full_iff.mp ha (J.down (R.q g))
  have eq := R.matrix_mix J hB a
  rw [ha,J.up_down (R.real g hg)] at eq
  have hs := hℓ _ ((R.coords.zero (g - mix B (J.up a))).mp (by rw [map_sub,eq,sub_self]))
  simpa [mix_apply,map_sum,hi] using hs

omit [CompactSpace X] in
theorem mix_zero (hB : Fixed ρ _ B) (a : ListVec K m) :
    mult (R.matrix J B) a = 0 ↔ mix B (J.up a) ∈ slice D Γ z 1 := by
  rw [← R.coords.zero,← R.matrix_mix J hB a]
  exact not_iff_not.mp (J.up_ne.symm)

def put (A : Rect K k m) : Tuple X n m :=
  fun j => mix R.P (J.up fun i => A i j)

theorem put_cont : Continuous (R.put J (m := m)) :=
  continuous_pi fun j => mix_cont continuous_const
    (J.up_cont.comp (continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)))

omit [CompactSpace X] in
@[simp] theorem put_zero : R.put J (0 : Rect K k m) = 0 := by
  funext j
  change mix R.P (J.up (0 : ListVec K k)) = 0
  rw [J.up_zero,map_zero]

omit [CompactSpace X] in
theorem put_fixed (A : Rect K k m) : Fixed ρ _ (R.put J A) := by
  intro hr
  funext j
  rw [Pi.star_apply,put,star_mix,R.fixed hr,J.up_fixed _ hr]

omit [CompactSpace X] in
theorem read_add (hB : Fixed ρ _ B) (A : Rect K k m) :
    R.matrix J (B + R.put J A) = R.matrix J B + A := by
  funext i j
  apply J.ofK.injective
  have hf : Fixed ρ _ (B + R.put J A) := fun hr => by
    rw [star_add,hB hr,R.put_fixed J A hr]
  rw [R.matrix_eval J hf,Pi.add_apply,Pi.add_apply,Pi.add_apply,map_add,map_add,
    R.matrix_eval J hB,put,R.read]
  rfl

end ColumnsBasis

end Primary
end Ensemble

