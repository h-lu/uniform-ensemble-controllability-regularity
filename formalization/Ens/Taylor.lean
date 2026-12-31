module

public import Ens.Record
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Real partials of the Taylor approximants on an interior compact set. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff Real ComplexConjugate
variable {Q U : Set ℂ} {n q h j : ℕ} {f g : ℂ → ℂ} {R : ℝ}

def ev (P : Polynomial ℂ) (z : ℂ) := P.eval z

theorem ev_entire (P : Polynomial ℂ) : Differentiable ℂ (ev P) := P.differentiable

theorem ev_smooth (P : Polynomial ℂ) : ContDiff ℝ ∞ (ev P) :=
  (ev_entire P).contDiff.restrict_scalars ℝ

theorem holo_dir (ho : IsOpen U) (hf : DifferentiableOn ℂ f U) (b) :
    EqOn (dir b f) (fun z => axis b * deriv f z) U := by
  intro z hz
  have hh := hf.differentiableAt (ho.mem_nhds hz)
  unfold dir
  rw [hh.fderiv_restrictScalars ℝ,hh.hasDerivAt.hasFDerivAt.fderiv]
  rfl

theorem holo_dir_holo (ho : IsOpen U) (hf : DifferentiableOn ℂ f U) (b) :
    DifferentiableOn ℂ (dir b f) U :=
  ((differentiable_const (axis b)).differentiableOn.mul (hf.deriv ho)).congr (holo_dir ho hf _)

theorem holo_conv {F : ℕ → ℂ → ℂ} (ho : IsOpen U) (hc : IsCompact Q) (hQ : Q ⊆ U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hf : DifferentiableOn ℂ f U)
    (h1 : ∀ n, ContDiff ℝ q (F n)) (h2 : ContDiff ℝ q f)
    (ht : TendstoLocallyUniformlyOn F f atTop U) : RecConv Q q F f := by
  induction q generalizing F f with
  | zero =>
    exact recConv_zero (fun n => (h1 n).continuous) h2.continuous
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp ht Q hQ hc)
  | succ q ih =>
    refine recConv_succ h1 h2
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp ht Q hQ hc) fun b =>
        ih (fun n => holo_dir_holo ho (hF n) b) (holo_dir_holo ho hf b)
          (fun n => dir_smooth (h1 n) b) (dir_smooth h2 b) ?_
    have h := (ContinuousLinearMap.mul ℂ ℂ (axis b)).uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn (ht.deriv (Eventually.of_forall hF) ho)
    exact (h.congr fun n => (holo_dir ho (hF n) b).symm).congr_right (holo_dir ho hf b).symm

open Polynomial in
theorem taylor_is_poly (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    ∃ P : Polynomial ℂ, ev P = p.partialSum n := by
  refine ⟨∑ j ∈ Finset.range n, X^j * C (p.coeff j),?_⟩
  funext z
  simp [ev,FormalMultilinearSeries.partialSum,eval_finsetSum]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem taylor_record (hc : IsCompact Q) (hR : 0 < R) (hQ : Q ⊆ ball 0 R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (h : ContDiff ℝ q f) :
    ∃ P : ℕ → Polynomial ℂ, RecConv Q q (fun n => ev (P n)) f := by
  let r : ℝ≥0 := ⟨R,hR.le⟩
  have hs := hf.hasFPowerSeriesOnBall (R := r) hR
  choose P hP using taylor_is_poly (cauchyPowerSeries f 0 R)
  refine ⟨P,holo_conv isOpen_ball hc hQ (fun n => (ev_entire _).differentiableOn)
    (hf.mono ball_subset_closedBall) (fun n => smooth_nat (ev_smooth _) _) h ?_⟩
  simp_rw [hP]
  have ht := hs.tendstoLocallyUniformlyOn
  rw [eball_coe] at ht
  simp only [zero_add] at ht
  exact ht

end Ensemble

