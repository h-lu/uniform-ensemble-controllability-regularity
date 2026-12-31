module

public import Ens.HolderOps
public import Ens.Isolate
public import Ens.Row

/-! Vertical coefficients of exact fractional smoothness. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

variable {h e d : ℕ} {t : ℝ} {L : RecDual Q q} {W : ThreeDual T}

open scoped Real
variable {r α : ℝ} {c : ℕ → ℝ} {m : ℕ}

theorem hClass_lip {C : ℝ≥0} (ha : α ∈ Icc (0:ℝ) 1) (hf : LipschitzWith C a) :
    HClass 0 α a := by
  refine hClass_zero ha hf.continuous (fun _ x =>
    ⟨ball x (1/2),ball_mem_nhds _ (by norm_num),C,C.coe_nonneg,?_⟩)
  intro y hy z hz
  by_cases he : y = z
  · rw [he,sub_self,norm_zero]; positivity
  have hd : dist y z ≤ 1 := by
    linarith [dist_triangle_right y z x,mem_ball.mp hy,mem_ball.mp hz]
  rw [← dist_eq_norm]
  refine (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  simpa using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd ha.2

theorem HClass.prim_iter (hf : HClass s α a) (h : ℕ) : HClass (s+h) α (ip h a) := by
  apply hClass_scalar hf.exp (ip_smooth hf.smooth _)
  rw [ip_deriv hf.smooth.continuous]
  exact hf.scalar

theorem ip_lip_class {C : ℝ≥0} (ha : α ∈ Icc (0:ℝ) 1) (hf : LipschitzWith C a) (s : ℕ) :
    HClass s α (ip s a) := by simpa using (hClass_lip ha hf).prim_iter s

theorem baseRow_reg (ha : α ∈ Icc (0:ℝ) 1) (hf : LipschitzWith 1 a) (s : ℕ) (j) :
    HClass s α (baseRow s a j) := by
  unfold baseRow
  split_ifs
  · exact .of_succ ha (by fun_prop)
  · exact ip_lip_class ha hf _

theorem HClass.vertical (hf : HClass s α a) :
    HClass s α (Ensemble.vertical a) :=
  (hf.comp_inner (f := Complex.im) (Complex.imCLM.contDiff)).comp_outer
    (g := Complex.ofReal) (fun _ => Complex.ofRealCLM.contDiff.contDiffAt)

variable {γ : ℝ}

theorem share_smooth (hr : Rate r γ) (i : Fin d) (m : ℕ) :
    ContDiff ℝ m (share d m r i) := by
  unfold share
  split_ifs
  · exact contDiff_const
  · exact (amp_limited hr i m).smooth hr (by simp)

theorem share_reg (ha : α ∈ Icc (0:ℝ) 1) (hr : Rate r γ)
    (hm : s ≤ m) (he : s = m → α = γ) (i : Fin d) :
    HClass s α (share d m r i) := by
  rcases hm.eq_or_lt with rfl|hlt
  · have heq := he rfl
    subst γ
    apply hClass_scalar ha (share_smooth hr _ _)
    intro hp
    unfold share
    split_ifs
    · exact (HClass.of_succ ha (f := fun _ : ℝ => (1:ℝ)) (s := s) contDiff_const).scalar
        hp
    · obtain ⟨C,hC,h⟩ := (amp_limited hr i s).holder hr
      exact fun _ => ⟨univ,univ_mem,C,hC,fun y _ z _ => by rw [Real.dist_eq]; exact h y z⟩
  · exact .of_succ ha ((share_smooth hr i m).of_le (by exact_mod_cast Nat.succ_le_of_lt hlt))

end Ensemble

