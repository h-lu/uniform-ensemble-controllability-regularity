module

public import Ens.Conjugate

/-! Realization of each prescribed constant matrix in the sharp range of Theorem C. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

theorem hClass_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ha : α ∈ Icc (0:ℝ) 1)
    (c : F) : HClass s α (fun _ : E => c) := .of_succ ha contDiff_const

def HClass.restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : HClass s α f) (S : Set E) : C(S,F) :=
  ⟨fun x => f x,h.smooth.continuous.comp continuous_subtype_val⟩

namespace Template
variable {ι : K →+* ℂ} (D : Template ι S n) [CompactSpace S]

set_option maxHeartbeats 800000 in
include D in
theorem fixed_basis [NeZero l] (ht : Transfer ι) (ha : α ∈ Icc (0:ℝ) 1)
    (hw : s+2 ≤ l) {W : Mat K n l} (hW : Function.Injective (Matrix.toEuclideanLin W)) :
    ∃ A : C(S,Mat K n n), Regular S s α A ∧ Controllable A (ContinuousMap.const S W) := by
  obtain ⟨b,hb,h0,hc⟩ := D.inputs ht ha hw
  obtain ⟨P,R,L,hp,hr,hv,hL⟩ := aligned hW
  let V := P * W
  let e := (Pi.single (0 : Fin l) (1 : K) : Fin l → K)
  let M (x : Vec ℝ 2) := copies n (b x - e)
  have hM : HClass s α M :=
    copies_reg _ ha fun j => (hb j).sub (hClass_const ha (e j))
  let N (x : Vec ℝ 2) := M x * L
  have hN : HClass s α N := hM.mat_mul (hClass_const ha L)
  have hsq (x : Vec ℝ 2) : N x * N x = 0 :=
    shear_sq hv hL (by simp [e,h0])
  let U (x : Vec ℝ 2) := (1 + N x) * P
  let T (x : Vec ℝ 2) := R * (1 - N x)
  have hU : HClass s α U := ((hClass_const ha 1).add hN).mat_mul (hClass_const ha P)
  have hT : HClass s α T := (hClass_const ha R).mat_mul ((hClass_const ha 1).sub hN)
  have hUT (x) : U x * T x = 1 := by
    unfold U T
    rw [mul_assoc,← mul_assoc P R,hp,one_mul,shear_inverse (hsq x)]
  have hTU (x) : T x * U x = 1 := mul_eq_one_comm.mp (hUT x)
  let B (x : Vec ℝ 2) := U x * W
  have hB : HClass s α B := hU.mat_mul (hClass_const ha W)
  have hctrl : Controllable D.drift (hB.restrict S) := by
    refine hc _ (V - copies n e) (fun i => ?_) (fun x => ?_)
    · have h : V i 0 = 1 := congrFun hv i
      simp [h,e]
    · change (1+M x * L) * P * W = _
      rw [Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,hL,Matrix.mul_one]
      ext i j
      simp [V,M]
      abel
  have hA : HClass s α D.ambient := .of_succ ha (D.ambient_smooth.of_le (by simp))
  have hA' := (hT.mat_mul hA).mat_mul hU
  refine ⟨hA'.restrict S,hA'.regular S,
    conjugate_control (U := hU.restrict S) (V := hT.restrict S)
      (ContinuousMap.ext fun x => hUT x) (ContinuousMap.ext fun x => hTU x)
      (ContinuousMap.ext fun _ => rfl) (fun x => ?_) hctrl⟩
  change W = T x * (U x * W)
  rw [← Matrix.mul_assoc,hTU,Matrix.one_mul]

include D in
theorem constant (ht : Transfer ι) (ha : α ∈ Icc (0:ℝ) 1) (B₀ : Mat K n m)
    (hw : s+2 ≤ B₀.rank) :
    ∃ A : C(S,Mat K n n), Regular S s α A ∧ Controllable A (ContinuousMap.const S B₀) := by
  let _ : NeZero B₀.rank := ⟨by omega⟩
  obtain ⟨W,hr,hW⟩ := basis_matrix B₀
  obtain ⟨A,hA,h⟩ := D.fixed_basis ht ha hw hW
  exact ⟨A,hA,controllable_const_mono A h hr.le⟩

end Template
end Ensemble

