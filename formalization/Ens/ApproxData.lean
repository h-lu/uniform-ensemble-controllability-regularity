module

public import Ens.Data
public import Ens.Rectangle

/-! Local convergence of the actual ordered derivatives in area, from either frozen target. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {Q U T : Set ℂ} {d m q s : ℕ} {p : ℝ≥0∞}
  {f : ℂ → Vec ℂ d} {J : Jets d q}

variable {A : ℂ → Mat ℂ d m}

theorem vector_smooth_iff {w : WithTop ℕ∞} :
    ContDiffOn ℝ w f U ↔ ∀ i, ContDiffOn ℝ w (fun z => f z i) U := by
  let e : Vec ℂ d ≃L[ℝ] (Fin d → ℂ) := PiLp.continuousLinearEquiv 2 ℝ _
  exact ⟨fun h => contDiffOn_pi.mp (e.contDiff.comp_contDiffOn h), fun h =>
    e.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr h)⟩

theorem profile_smooth (ho : IsOpen U) (hA : ContDiffOn ℝ s A U) (P : Fin m → Polynomial ℂ) :
    ContDiffOn ℝ s (productProfile A P) U :=
  vector_smooth_iff.mpr fun i => smooth_product (F := entryRows A) ho (mat_smooth_iff.mp hA)
    (polyCol_holo P).differentiableOn i

theorem partial_sub {j : ℕ} {v : Directions j} {g : ℂ → Vec ℂ d} {z : ℂ}
    (hf : ContDiffAt ℝ q f z) (hg : ContDiffAt ℝ q g z) (hj : j ≤ q) :
    realPartial v (f - g) z = realPartial v f z - realPartial v g z := by
  unfold realPartial
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj))]
  rfl

def SmoothLimit (Q : Set ℂ) (q : ℕ) (A : ℂ → Mat ℂ d m) : Prop :=
  ∀ T ⊆ interior Q, IsCompact T → ∀ f : ℂ → Vec ℂ d, ContDiff ℝ ∞ f →
    ∃ P : ℕ → Fin m → Polynomial ℂ, ∀ (j : Fin (q+1)) (v : Directions j.val),
      Tendsto (fun n => ∫ z in T, ‖realPartial v (f - productProfile A (P n)) z‖)
        atTop (𝓝 0)

theorem error_sequence : ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) :=
  ⟨fun n => 1 / ((n:ℝ)+1),fun _ => by positivity,tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem ClassicalDense.limit (h : ClassicalDense Q q A) : SmoothLimit Q q A := by
  intro T hT ht f hf
  obtain ⟨e,he,he'⟩ := error_sequence
  have hf' : ContDiff ℝ q f := hf.of_le (by simp)
  have hd := classical_of_contDiff isOpen_univ (subset_univ Q) hf'.contDiffOn
  choose P H hh hp using fun n => h.2 f _ hd (e n) (he n)
  refine ⟨P,fun j v => ?_⟩
  have hlim := he'.mul_const (volume.real T)
  rw [zero_mul] at hlim
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) hlim
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const ht.measure_lt_top (fun z hz => ?_)
  have hz' := hT hz
  have h0 := lt_of_le_of_lt (le_iSup (fun x : Q => ‖(H n j v - actualJets q f j v) x‖ₑ)
    ⟨z,interior_subset hz'⟩) (hp n j v)
  have h1 : ‖H n j v z - realPartial v f z‖ ≤ e n := by
    exact (ENNReal.ofReal_le_ofReal_iff (he n).le).mp (by
      rw [ofReal_norm]
      exact h0.le)
  rw [norm_norm,partial_sub hf'.contDiffAt
    ((hh n).1.contDiffAt (isOpen_interior.mem_nhds hz')) (Nat.le_of_lt_succ j.isLt),
    norm_sub_rev,← ((hh n).2 j v).2.1 hz']
  exact h1


def massFactor (T : Set ℂ) (p : ℝ≥0∞) : ℝ := (volume T ^ (1 - 1 / p.toReal)).toReal

theorem area_of_eLp {E : Type} [NormedAddCommGroup E] {g : ℂ → E} {ε : ℝ}
    (ht : IsCompact T) (hp : 1 ≤ p) (hp' : p < ⊤) (hg : AEStronglyMeasurable g (volume.restrict T))
    (he : 0 ≤ ε) (h : eLpNorm g p (volume.restrict T) ≤ ENNReal.ofReal ε) :
    (∫ z in T, ‖g z‖) ≤ ε * massFactor T p := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,div_one] at h1
  have h2 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp'.ne hp
  have h3 : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr (div_le_self zero_le_one h2)
  rw [integral_norm_eq_lintegral_eNorm hg,← eLpNorm_one_eq_lintegral_eNorm hg]
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h3 ht.measure_lt_top.ne))
      (h1.trans (mul_le_mul_left h _))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal he] at hb
  exact hb

theorem SobolevDense.limit (hc : IsCompact Q) (hp : 1 ≤ p) (hp' : p < ⊤)
    (hA : ContDiffOn ℝ q A (interior Q)) (h : SobolevDense Q q p A) : SmoothLimit Q q A := by
  intro T hT ht f hf
  obtain ⟨e,he,he'⟩ := error_sequence
  have hf' : ContDiff ℝ q f := hf.of_le (by simp)
  have hd := (classical_of_contDiff isOpen_univ (subset_univ Q) hf'.contDiffOn).toSobolev hc p
  choose P H hh hl using fun n => h.2 f _ hd (e n) (he n)
  refine ⟨P,fun j v => ?_⟩
  have hlim := he'.mul_const (massFactor T p)
  rw [zero_mul] at hlim
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) hlim
  have hg := profile_smooth isOpen_interior hA (P n)
  have hsub := Measure.restrict_mono (μ := volume) hT le_rfl
  have hEq : realPartial v (f - productProfile A (P n)) =ᵐ[volume.restrict T]
      (actualJets q f j v - H n j v) := by
    apply ae_mono hsub
    filter_upwards [(hh n).ae_partial hp hg j v,ae_restrict_mem isOpen_interior.measurableSet]
      with z hz hz'
    rw [partial_sub hf'.contDiffAt (hg.contDiffAt (isOpen_interior.mem_nhds hz'))
      (Nat.le_of_lt_succ j.isLt),Pi.sub_apply,hz]
    rfl
  have hme := ((hd.2 j v).1.sub ((hh n).2 j v).1).aestronglyMeasurable.mono_measure hsub
  refine area_of_eLp ht hp hp' (hme.congr hEq.symm) (he n).le ?_
  rw [eLpNorm_congr_ae hEq,eLpNorm_sub_comm]
  exact (eLpNorm_mono_measure _ hsub).trans (hl n j v).le

end Ensemble

