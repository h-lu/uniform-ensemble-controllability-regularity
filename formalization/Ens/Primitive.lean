module

public import Ens.Weight
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Real iterated primitives and compactness of normalized first primitives. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

def prim (a : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, a y
def ip (n : ℕ) (a : ℝ → ℝ) := prim^[n] a

theorem ip_succ (n : ℕ) (a) : ip (n+1) a = prim (ip n a) :=
  Function.iterate_succ_apply' prim n a

theorem prim_hasDeriv (ha : Continuous a) (x : ℝ) : HasDerivAt (prim a) (a x) x :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

theorem prim_deriv (ha : Continuous a) : deriv (prim a) = a :=
  funext fun x => (prim_hasDeriv ha x).deriv

theorem prim_cont (ha : Continuous a) : Continuous (prim a) :=
  continuous_iff_continuousAt.mpr fun x => (prim_hasDeriv ha x).continuousAt

theorem ip_cont (ha : Continuous a) (n : ℕ) : Continuous (ip n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [ip_succ]; exact prim_cont ih

theorem prim_smooth (ha : ContDiff ℝ s a) : ContDiff ℝ (s+1 : ℕ) (prim a) := by
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv,prim_deriv ha.continuous]
  exact ⟨fun x => (prim_hasDeriv ha.continuous x).differentiableAt,by simp,ha⟩

theorem ip_smooth (ha : ContDiff ℝ s a) (n : ℕ) : ContDiff ℝ (s+n : ℕ) (ip n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [ip_succ,← Nat.add_assoc]; exact prim_smooth ih

theorem ip_inf (ha : ContDiff ℝ ∞ a) (n : ℕ) : ContDiff ℝ ∞ (ip n a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [ip_succ,contDiff_infty_iff_deriv,prim_deriv ih.continuous]
    exact ⟨fun x => (prim_hasDeriv ih.continuous x).differentiableAt,ih⟩

theorem ip_deriv (ha : Continuous a) (n : ℕ) (s : ℕ) :
    iteratedDeriv (s+n) (ip n a) = iteratedDeriv s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,ip_succ,iteratedDeriv_succ',prim_deriv (ip_cont ha _),ih]

theorem prim_lip {B : ℝ≥0} (ha : Continuous a) (hB : ∀ y, ‖a y‖ ≤ B) :
    LipschitzWith B (prim a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold prim
  rw [dist_eq_norm,Real.dist_eq,intervalIntegral.integral_interval_sub_left
    (ha.intervalIntegrable _ _) (ha.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hB t

def RealLim (F : ℕ → ℝ → ℝ) (a : ℝ → ℝ) :=
  ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn F a atTop K

theorem RealLim.prim {F : ℕ → ℝ → ℝ} (h : RealLim F a) (hf : ∀ n, Continuous (F n))
    (ha : Continuous a) : RealLim (fun n => Ensemble.prim (F n)) (Ensemble.prim a) := by
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  let M := |R|+1
  have hM : 0 < M := by unfold M; positivity
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h _ (isCompact_Icc (a := -M) (b := M)))
    (ε/M) (by positivity)] with n hn
  intro x hx
  have hx' : |x| < M := by
    have h1 := hR hx
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h1
    unfold M
    linarith [le_abs_self R]
  unfold Ensemble.prim
  rw [dist_eq_norm,← intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
    ((hf n).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/M) ?_).trans_lt ?_
  · intro t ht
    rw [← dist_eq_norm]
    exact (hn _ (uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-M) M from ⟨by linarith,hM.le⟩)
      (abs_le.mp hx'.le) (uIoc_subset_uIcc ht))).le
  · rw [sub_zero]
    exact (mul_lt_mul_of_pos_left hx' (div_pos hε hM)).trans_eq (div_mul_cancel₀ ε hM.ne')


def lip0 (B : ℝ≥0) : Set C(ℝ,ℝ) :=
  {f | LipschitzWith B f ∧ f 0 = 0}

theorem lip0_compact (B : ℝ≥0) : IsCompact (lip0 B) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' lip0 B =
        (univ.pi fun x : ℝ => closedBall (0:ℝ) (B * dist x 0)) ∩ {f | LipschitzWith B f} := by
      ext f
      constructor
      · rintro ⟨f,⟨h,h'⟩,rfl⟩
        refine ⟨fun x _ => ?_,h⟩
        change dist (f x) 0 ≤ _
        simpa only [h'] using h.dist_le_mul x 0
      · rintro ⟨h,h'⟩
        refine ⟨⟨f,h'.continuous⟩,⟨h',?_⟩,rfl⟩
        simpa using h 0 (mem_univ 0)
    rw [he]
    exact (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).inter_right
      (isClosed_setOfPred_lipschitzWith _)
  · exact (LipschitzWith.uniformEquicontinuous _ B (fun f => f.property.1)).equicontinuous

theorem primitive_subseq {B : ℝ≥0} {F : ℕ → ℝ → ℝ} (hF : ∀ n, Continuous (F n))
    (hb : ∀ n y, ‖F n y‖ ≤ B) :
    ∃ b : ℝ → ℝ, LipschitzWith B b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      RealLim (fun n => prim (F (φ n))) b := by
  let v := fun n => (⟨prim (F n),prim_cont (hF n)⟩ : C(ℝ,ℝ))
  have hv (n : ℕ) : v n ∈ lip0 B :=
    ⟨prim_lip (hF n) (hb n),by simp [v,prim]⟩
  obtain ⟨b,hb',φ,hφ,h⟩ := (lip0_compact B).tendsto_subseq hv
  exact ⟨b,hb'.1,φ,hφ,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h⟩

end Ensemble

