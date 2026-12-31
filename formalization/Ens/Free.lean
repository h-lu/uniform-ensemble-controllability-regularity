module

public import Ens.Template

/-! A rank-one regular input and its permissible constant column shifts. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {s l k : ℕ} {α : ℝ} {S : Set (Vec ℝ 2)}

def copies (n : ℕ) (u : Fin m → K) : Mat K n m := Matrix.of fun _ j => u j

omit [RCLike K] in
@[simp] theorem copies_apply (u : Fin m → K) (i : Fin n) (j) : copies n u i j = u j := rfl

theorem copies_rank [NeZero m] (hn : 0 < n) {u : Fin m → K} (hu : u 0 = 1) :
    (copies n u).rank = 1 := by
  have h : copies n u = Matrix.vecMulVec (fun _ => 1) u := by ext; simp [Matrix.vecMulVec_apply]
  apply le_antisymm (by rw [h]; exact Matrix.rank_vecMulVec_le _ _)
  by_contra! h0
  have he : (copies n u).rank = 0 := by omega
  rw [rank_eq_finrank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at he
  have ht : copies n u = 0 := Matrix.toEuclideanLin.injective (he.trans (map_zero _).symm)
  have hz := Matrix.ext_iff.mpr ht ⟨0,hn⟩ 0
  simp [hu] at hz

theorem copies_reg {b : Vec ℝ 2 → Fin m → K} (n : ℕ) (ha : α ∈ Icc (0:ℝ) 1)
    (hb : ∀ j, HClass s α (fun x => b x j)) :
    HClass s α (fun x => copies n (b x)) :=
  hClass_matrix ha fun _ j => hb j

namespace Template
variable {ι : K →+* ℂ} (D : Template ι S n) [CompactSpace S]

theorem inputs [NeZero m] (ht : Transfer ι) (ha : α ∈ Icc (0:ℝ) 1)
    (hw : s+2 ≤ m) :
    ∃ b : Vec ℝ 2 → Fin m → K, (∀ j, HClass s α (fun x => b x j)) ∧
      (∀ x, b x 0 = 1) ∧
      ∀ (B : C(S,Mat K n m)) (V : Mat K n m), (∀ i, V i 0 = 0) →
        (∀ x : S, B x = V + copies n (b x)) → Controllable D.drift B := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  obtain ⟨a,hl,hb⟩ := D.images.row t
  let b (x : Vec ℝ 2) (j : Fin (t+2)) : K := baseRow t a j (D.height x) • (1:K)
  refine ⟨b,fun j => ?_,fun x => by simp [b],?_⟩
  · have hr := ((baseRow_reg ha hl t j).mono (show s ≤ t by omega)).comp_inner
      (D.smooth.of_le (by simp) : ContDiff ℝ (↑s + 1) D.height)
    exact hr.comp_outer (g := fun x : ℝ => x • (1:K)) (fun _ => by fun_prop)
  intro B V hV hB
  have hz : DiagRows (intoC ht.cont D.drift) D.r D.z := D.action
  refine ht.down D.drift B (hz.driven D.joint D.sep hb (fun x => by simp) fun i => ?_)
  let v (j) : Vec ℂ n := WithLp.toLp 2 (fun k => ι (V k j))
  refine ⟨fun j => D.r i (v j),?_,fun j x => ?_⟩
  · change D.r i (v 0) = 0
    rw [show v 0 = 0 by ext k; simp [v,hV],map_zero]
  let u : Vec ℂ n := WithLp.toLp 2 (fun _ => 1)
  have he : column (intoC ht.cont B) j x =
      v j + (baseRow t a j (D.height x) : ℂ) • u := by
    ext k
    rw [column_apply]
    change ι (B x k j) = _
    rw [hB x]
    simp [b,v,u,ht.real]
  rw [he,map_add,map_smul,show D.r i u = 1 from D.unit i,smul_eq_mul,mul_one]

include D in
theorem free (ht : Transfer ι) (hn : 0 < n) (ha : α ∈ Icc (0:ℝ) 1)
    (hw : s+2 ≤ m) :
    ∃ (A : C(S,Mat K n n)) (B : C(S,Mat K n m)),
      (Regular S s α A ∧ Regular S s α B ∧ Controllable A B) ∧ SpecialPair ι A B := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨b,hb,h0,hc⟩ := D.inputs ht ha hw
  have h := copies_reg n ha hb
  let B : C(S,Mat K n m) :=
    ⟨fun x => copies n (b x),h.smooth.continuous.comp continuous_subtype_val⟩
  have hA : HClass s α D.ambient := .of_succ ha (D.ambient_smooth.of_le (by simp))
  refine ⟨D.drift,B,⟨hA.regular S,h.regular S,hc B 0 (fun _ => rfl) (fun _ => (zero_add _).symm)⟩,
    ⟨D.lin,D.off,fun _ => rfl⟩,fun x => ⟨D.normal x,copies_rank hn (h0 x),D.simple x⟩⟩

end Template
end Ensemble

