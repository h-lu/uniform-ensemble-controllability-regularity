module

public import Ens.Factor

/-! Continuity of multipliers and bounded convergence for the area functionals. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

theorem bounded_eLp_limit {X E : Type*} [NormedAddCommGroup E] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {F : ℕ → X → E} (hF : ∀ n, MemLp (F n) p μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ C) (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) p μ) atTop (𝓝 0) := by
  have h1 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have ht : Tendsto (fun n => ∫ x, ‖F n x‖ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hi := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => ‖F n x‖ ^ p.toReal) (f := fun _ => 0)
      (fun _ => C ^ p.toReal)
      (fun n => ((hF n).integrable_norm_rpow hp hp').aestronglyMeasurable)
      (integrable_const _) (by
        intro n
        filter_upwards [hC n] with x hx
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hx h1.le)
      (by
        filter_upwards [h] with x hx
        simpa only [norm_zero,Real.zero_rpow h1.ne'] using
          hx.norm.rpow_const (p := p.toReal) (Or.inr h1.le))
    simpa only [integral_zero] using hi
  have he : (fun n => eLpNorm (F n) p μ) = fun n =>
      ENNReal.ofReal ((∫ x, ‖F n x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹) :=
    funext fun n => (hF n).eLpNorm_eq_integral_rpow_norm hp hp'
  rw [he]
  simpa only [Real.zero_rpow (inv_pos.mpr h1).ne',ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (ht.rpow_const (p := p.toReal⁻¹) (Or.inr (inv_pos.mpr h1).le))

theorem cube_ae (hf : InThree T f) : ⇑(cube T f) =ᵐ[volume.restrict T] f := by
  rw [cube_eq hf]
  exact hf.coeFn_toLp

theorem cube_congr (hf : InThree T f) (he : f =ᵐ[volume.restrict T] g) :
    cube T f = cube T g :=
  Lp.ext ((cube_ae hf).trans (he.trans (cube_ae (hf.ae_eq he)).symm))

theorem cube_bounded_limit (hc : IsCompact T) {F : ℕ → ℂ → ℂ} (hF : ∀ n, InThree T (F n))
    (hf : InThree T f) {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂volume.restrict T, ‖F n x‖ ≤ C)
    (h : ∀ᵐ x ∂volume.restrict T, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => cube T (F n)) atTop (𝓝 (cube T f)) := by
  have _ : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have h1 : ∀ᵐ x ∂volume.restrict T, ‖f x‖ ≤ C := by
    filter_upwards [h,ae_all_iff.mpr hC] with x hx h'
    exact le_of_tendsto hx.norm (Eventually.of_forall h')
  have ht := bounded_eLp_limit (p := 3) (by norm_num) (by finiteness)
    (fun n => (hF n).sub hf) (C := C+C) (by
      intro n
      filter_upwards [hC n,h1] with x hx hx' using (norm_sub_le _ _).trans (add_le_add hx hx'))
    (by
      filter_upwards [h] with x hx
      simpa only [sub_self,Pi.sub_apply] using hx.sub (tendsto_const_nhds (x := f x)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← cube_sub (hF _) hf,cube_norm ((hF _).sub hf),ENNReal.toReal_zero,Function.comp_def]
    using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht


theorem inThree_mul (hc : IsCompact T) (hf : InThree T f) (hg : Continuous g) :
    InThree T (f*g) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  rw [Pi.mul_apply,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem inThree_cont (hc : IsCompact T) (hg : Continuous g) : InThree T g :=
  mem_on_compact hg.continuousOn hc 3

def multThree (hc : IsCompact T) (hg : Continuous g) : Three T →L[ℂ] Three T :=
  let L : Three T →ₗ[ℂ] Three T :=
    { toFun := fun u => cube T (⇑u * g)
      map_add' := by
        intro a b
        have h1 := inThree_mul hc (Lp.memLp a) hg
        have h2 := inThree_mul hc (Lp.memLp b) hg
        rw [← cube_add h1 h2]
        apply cube_congr (inThree_mul hc (Lp.memLp _) hg)
        filter_upwards [Lp.coeFn_add a b] with x hx
        simp only [Pi.mul_apply,hx,Pi.add_apply,add_mul]
      map_smul' := by
        intro a b
        rw [RingHom.id_apply,← cube_smul (inThree_mul hc (Lp.memLp b) hg)]
        apply cube_congr (inThree_mul hc (Lp.memLp _) hg)
        filter_upwards [Lp.coeFn_smul a b] with x hx
        simp only [Pi.mul_apply,hx,Pi.smul_apply,smul_mul_assoc] }
  have hb : ∃ C : ℝ, ∀ u : Three T, ‖L u‖ ≤ C * ‖u‖ := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨C,fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
    filter_upwards [ae_restrict_mem hc.measurableSet,cube_ae (inThree_mul hc (Lp.memLp u) hg)]
      with x hx he
    change ‖cube T (⇑u * g) x‖ ≤ _
    rw [he,Pi.mul_apply,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  L.mkContinuous hb.choose hb.choose_spec

theorem multThree_cube (hc : IsCompact T) (hg : Continuous g) (hf : InThree T f) :
    multThree hc hg (cube T f) = cube T (f*g) := by
  change cube T (⇑(cube T f) * g) = _
  apply cube_congr (inThree_mul hc (Lp.memLp _) hg)
  filter_upwards [cube_ae hf] with x hx
  simp only [Pi.mul_apply,hx]

end Ensemble

