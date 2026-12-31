module

public import Ens.ApproxData

/-! Necessity of the exact column count in both parts of Theorem D. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {Q U T : Set ℂ} {d m q s : ℕ} {p : ℝ≥0∞}
  {f : ℂ → Vec ℂ d} {J : Jets d q}

variable {A : ℂ → Mat ℂ d m} {α : ℝ} {j : ℕ}

theorem dbJ_component_bound (ho : IsOpen U) (hf : ContDiffOn ℝ q f U) (hj : j ≤ q)
    (i : Fin d) {z : ℂ} (hz : z ∈ U) :
    ‖dbJ j (fun x => f x i) z‖ ≤ ‖dbEval j‖ * ∑ v : Directions j, ‖realPartial v f z‖ := by
  let L : Vec ℂ d →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  change ‖dbJ j (L ∘ f) z‖ ≤ _
  rw [dbJ_eq_eval ho (L.contDiff.comp_contDiffOn hf) hj hz]
  refine ((dbEval j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro v
  rw [partial_post L (hf.contDiffAt (ho.mem_nhds hz)) hj]
  exact (PiLp.norm_apply_le (realPartial v f z) i).trans
    (Finset.single_le_sum (f := fun v : Directions j => ‖realPartial v f z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _))

theorem dbJ_area_bound (ho : IsOpen U) (hT : T ⊆ U) (ht : IsCompact T)
    (hf : ContDiffOn ℝ q f U) (hj : j ≤ q) (i : Fin d) :
    areaNorm T (dbJ j (fun x => f x i)) ≤
      ‖dbEval j‖ * ∑ v : Directions j, ∫ z in T, ‖realPartial v f z‖ := by
  have hi (v : Directions j) : IntegrableOn (fun z => ‖realPartial v f z‖) T := by
    refine ContinuousOn.integrableOn_compact ht fun z hz => ?_
    exact (partial_continuous v (hf.contDiffAt (ho.mem_nhds (hT hz))) hj).norm.continuousWithinAt
  have hd := (dbJ_cont ho (vector_smooth_iff.mp hf i) hj).mono hT
  rw [← integral_finsetSum (f := fun v z => ‖realPartial v f z‖) _ (fun v _ => hi v),
    ← integral_const_mul]
  exact setIntegral_mono_on (hd.norm.integrableOn_compact ht)
    ((integrable_finsetSum _ (fun v _ => hi v)).const_mul _) ht.measurableSet
      (fun _ hz => dbJ_component_bound ho hf hj i (hT hz))

theorem SmoothLimit.localJets (hA : ContDiffOn ℝ q A (interior Q))
    (h : SmoothLimit Q q A) : LocalJetDense q (entryRows A) (interior Q) := by
  intro T hT ht H hH
  let f (z : ℂ) : Vec ℂ d := WithLp.toLp 2 (fun i => H i z)
  have hf : ContDiff ℝ ∞ f :=
    contDiffOn_univ.mp (vector_smooth_iff.mpr fun i => (hH i).contDiffOn)
  obtain ⟨P,hP⟩ := h T hT ht f hf
  refine ⟨P,fun i j hj => ?_⟩
  have hl := tendsto_finsetSum (Finset.univ : Finset (Directions j))
    (fun v _ => hP ⟨j,Nat.lt_succ_of_le hj⟩ v)
  rw [Finset.sum_const_zero] at hl
  have hl' := hl.const_mul ‖dbEval j‖
  rw [mul_zero] at hl'
  refine squeeze_zero (fun n => areaNorm_nonneg _ _) (fun n => ?_) hl'
  have hd : ContDiffOn ℝ q (f - productProfile A (P n)) (interior Q) :=
    (hf.of_le (by simp)).contDiffOn.sub (profile_smooth isOpen_interior hA _)
  exact dbJ_area_bound isOpen_interior hT ht hd hj i

theorem classical_lower_D (hQ : Rectangle Q) (hd : 0 < d) (hq : q ≤ s)
    (hA : Regular Q s α (Q.domRestrict A)) (h : ClassicalDense Q q A) :
    columnCount d s q α ≤ m :=
  local_jet_lower hQ.open_nonempty hd hq hA
    (h.limit.localJets ((regular_smooth hA).of_le (by exact_mod_cast hq)))

theorem sobolev_lower_D (hQ : Rectangle Q) (hd : 0 < d) (hq : q ≤ s)
    (hp : 1 ≤ p) (hp' : p < ⊤)
    (hA : Regular Q s α (Q.domRestrict A)) (h : SobolevDense Q q p A) :
    columnCount d s q α ≤ m := by
  have hs : ContDiffOn ℝ q A (interior Q) := (regular_smooth hA).of_le (by exact_mod_cast hq)
  exact local_jet_lower hQ.open_nonempty hd hq hA
    ((h.limit hQ.compact hp hp' hs).localJets hs)

end Ensemble

