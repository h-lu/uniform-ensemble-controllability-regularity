module

public import Ens.AvgLp
public import Ens.JetApprox

/-! Simultaneous density for the two definitions at the sharp width. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {Q : Set ℂ} {q d m : ℕ} {p : ℝ≥0∞}
  {f : ℂ → Vec ℂ d} {J : Jets d q} {A : ℂ → Mat ℂ d m} {ε : ℝ}

theorem ClassicalData.smooth_near (h : ClassicalData Q q f J) (hQ : Rectangle Q)
    (he : 0 < ε) :
    ∃ g : ℂ → Vec ℂ d, ContDiff ℝ ∞ g ∧ ∀ j v, ∀ z ∈ Q,
      ‖actualJets q g j v z - J j v z‖ < ε := by
  obtain ⟨D⟩ := hQ.inset
  have hs := h.toSobolev hQ.compact 1
  have ht : ∀ᶠ n in atTop, ∀ j v, ∀ z ∈ Q,
      ‖actualJets q (D.sample n f) j v z - J j v z‖ < ε := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro v
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (D.scaled_limit (h.2 j v).1 j.val) ε he] with n hn
    intro z hz
    unfold actualJets
    rw [D.sample_partial n le_rfl hs j v hz,← dist_eq_norm,dist_comm]
    exact hn z hz
  obtain ⟨n,hn⟩ := ht.exists
  exact ⟨_,D.sample_smooth n (memLp_one_iff_integrable.mp hs.1),hn⟩

theorem SobolevData.smooth_near (h : SobolevData Q q p f J) (hQ : Rectangle Q)
    (hp : 1 ≤ p) (hp' : p < ⊤) (he : 0 < ε) :
    ∃ g : ℂ → Vec ℂ d, ContDiff ℝ ∞ g ∧ ∀ j v,
      eLpNorm (actualJets q g j v - J j v) p (volume.restrict (interior Q)) < ENNReal.ofReal ε := by
  obtain ⟨D⟩ := hQ.inset
  let _ : IsFiniteMeasure (volume.restrict (interior Q)) := isFiniteMeasure_restrict.mpr hQ.finite.ne
  have ht : ∀ᶠ n in atTop, ∀ j v,
      eLpNorm (actualJets q (D.sample n f) j v - J j v) p (volume.restrict (interior Q)) <
        ENNReal.ofReal ε := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro v
    filter_upwards [D.scaled_close hp hp' (h.2 j v).1 j.val he] with n hn
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hn
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    simp only [Pi.sub_apply,actualJets,D.sample_partial n hp h j v (interior_subset hz)]
  obtain ⟨n,hn⟩ := ht.exists
  exact ⟨_,D.sample_smooth n (h.1.integrable hp),hn⟩

theorem JetApprox.classicalData (h : JetApprox Q q A) (P) :
    ClassicalData Q q (productProfile A P) (actualJets q (productProfile A P)) :=
  classical_of_contDiff isOpen_univ (subset_univ Q)
    (profile_smooth isOpen_univ h.1.contDiffOn P)

theorem JetApprox.classical (h : JetApprox Q q A) (hQ : Rectangle Q) : ClassicalDense Q q A := by
  refine ⟨fun P => ⟨_,h.classicalData P⟩,?_⟩
  intro f J hf ε he
  have hp : 0 < ε/2/2 := by positivity
  obtain ⟨g,hg,hf'⟩ := hf.smooth_near hQ hp
  obtain ⟨P,hP⟩ := h.2 g hg _ hp
  refine ⟨P,_,h.classicalData P,fun j v =>
    lt_of_le_of_lt (iSup_le ?_) ((ENNReal.ofReal_lt_ofReal_iff he).mpr (half_lt_self he))⟩
  intro z
  rw [← ofReal_norm,Pi.sub_apply]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_sub_le_of_le (hP j v z z.2).le
    (show ‖J j v z - realPartial v g z‖ ≤ ε/2/2 from
      (norm_sub_rev _ _).trans_le (hf' j v z z.2).le)).trans_eq (add_halves _) |>.trans' ?_
  simp only [actualJets,sub_sub_sub_cancel_right,le_refl]

theorem JetApprox.sobolev (h : JetApprox Q q A) (hQ : Rectangle Q)
    (hp : 1 ≤ p) (hp' : p < ⊤) : SobolevDense Q q p A := by
  refine ⟨fun P => ⟨_,(h.classicalData P).toSobolev hQ.compact p⟩,?_⟩
  intro f J hf ε he
  obtain ⟨g,hg,hf'⟩ := hf.smooth_near hQ hp hp' (half_pos he)
  obtain ⟨δ,hδ,hd⟩ := lp_from_uniform (E := Vec ℂ d) hQ p (half_pos he)
  obtain ⟨P,hP⟩ := h.2 g hg _ hδ
  have hs := h.classicalData P
  refine ⟨P,_,hs.toSobolev hQ.compact p,fun j v =>
    lp_halves he (lp_triangle hp _ (actualJets q g j v) _) (hd _ ?_ (hP j v)) (hf' j v)⟩
  have hg' := classical_of_contDiff isOpen_univ (subset_univ Q) (smooth_nat hg q).contDiffOn
  exact (hs.2 j v).1.sub (hg'.2 j v).1

end Ensemble

