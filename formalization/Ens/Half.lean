module

public import Ens.Join

/-! Upper-half localization with the multiplier controlled on the lower side. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

variable {V H : ℂ → Col L m}

def below (Z : Set ℂ) (a : ℝ) := Z ∩ {z : ℂ | z.im ≤ a}

theorem below_compact (hk : IsCompact Z) (a : ℝ) : IsCompact (below Z a) :=
  hk.inter_right (isClosed_le Complex.continuous_im continuous_const)

theorem half_seq (hk : IsCompact Z) (hV : Continuous V) (hH : Continuous H)
    (hab : a < b) (hz : ∀ z ∈ Z, z.im ≤ b → H z = 0) (he : 0 < ε) :
    ∃ u v : ℂ → Col L m, Continuous u ∧ Continuous v ∧
      (∀ z ∈ Z, dist (u z) (H z) < ε) ∧ (∀ z ∈ Z, dist (v z) (V z) < ε+ε) ∧
      ∃ (A : ℕ → Pol m) (p : ℕ → Polynomial ℂ),
        Small Z (fun n z => jets L (A n) z + times (v z) (jet L (p n) z) - u z) ∧
        Small (below Z a) (fun n => jet L (p n)) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball 0).mp hk.isBounded
  let R := |r| + 1
  have hR : 0 < R := by unfold R; positivity
  have hZ : Z ⊆ ball 0 R := hr.trans (ball_subset_ball (by unfold R; linarith [le_abs_self r]))
  have hj : ∀ z ∈ Z, z.re ∈ Icc (-R) R := by
    intro z hz
    apply abs_le.mp
    exact (Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp (hZ hz)).le
  let δ := (b-a)/4
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨φ,hc,hφ,h⟩ := good_exists L isCompact_Icc (convex_Icc (-R) R)
    ⟨neg_nonpos.mpr hR.le,hR.le⟩ hd
  have h0 : ∀ z ∈ Z, transverse φ z ≤ b-δ → H z = 0 := by
    intro z hy ht
    apply hz z hy
    unfold transverse at ht
    linarith [(abs_lt.mp (hφ z.re)).2]
  obtain ⟨S,T,hs,ht,hst,h1,h2⟩ := h.split hk hc hj hH (hV.sub hH) he
    (show a+δ < b-δ by unfold δ; linarith) h0
  obtain ⟨u,v,hu,hv,hu',hv',A,p,hA,hp⟩ := joined hc hR hs ht hst h1 h2
  refine ⟨u,v,hu,hv,hu',hv',A,p,hA.mono hZ,hp.mono fun z h => ⟨hZ h.1,?_⟩⟩
  change z.im - φ z.re ≤ a+δ
  linarith [(abs_lt.mp (hφ z.re)).1,show z.im ≤ a from h.2]

theorem small_times (hf : Continuous v) (hp : Small Z (fun n => jet L (p n))) :
    Small Z (fun n z => times (v z) (jet L (p n) z)) := by
  intro z hz
  have ht := (hf.tendsto z).comp (show Tendsto Prod.snd (around z) (𝓝 z) from tendsto_snd)
  have hlim := times_cont.continuousAt.tendsto.comp (ht.prodMk_nhds (hp z hz))
  simpa only [Function.comp_def,times_zero] using hlim

theorem patch (hV : Continuous V) (hv : Continuous v) (hab : a < b)
    (he : 0 < ε) (h : ∀ z ∈ Z, dist (v z) (V z) < ε) :
    ∃ w : ℂ → Col L m, Continuous w ∧ (∀ z ∈ Z, dist (w z) (V z) < ε) ∧
      (∀ z : ℂ, z.im ≤ a → w z = V z) ∧ (∀ z : ℂ, b ≤ z.im → w z = v z) := by
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := a))
    (isClosed_Ici (a := b)) (disjoint_left.mpr fun _ hx hy => hab.not_ge (le_trans hy hx))
  let w (z : ℂ) := χ z.im • v z + (1-χ z.im) • V z
  have hc := χ.continuous.comp Complex.continuous_im
  refine ⟨w,(hc.smul hv).add ((continuous_const.sub hc).smul hV),fun z hz => ?_,
    fun z hz => ?_,fun z hz => ?_⟩
  · exact convex_ball (V z) ε (h _ hz) (mem_ball_self he) (hχ _).1 (sub_nonneg.mpr
      (hχ _).2) (add_sub_cancel _ _)
  · simp only [w,h0 hz,Pi.zero_apply,zero_smul,sub_zero,one_smul,zero_add]
  · simp only [w,h1 hz,Pi.one_apply,one_smul,sub_self,zero_smul,add_zero]


theorem half_mux (hk : IsCompact Z) (hV : Continuous V) (hH : Continuous H)
    (hab : a < b) (hz : ∀ z ∈ Z, z.im ≤ b → H z = 0) (he : 0 < ε) :
    ∃ v : ℂ → Col L m, Continuous v ∧ (∀ z ∈ Z, dist (v z) (V z) < ε) ∧
      (∀ z : ℂ, z.im ≤ a → v z = V z) ∧
      ∀ w : ℂ → Col L m, ContinuousOn w Z → (∀ z ∈ Z, a < z.im → w z = v z) →
      ∀ δ > 0, ∃ (A : Pol m) (p : Polynomial ℂ),
        (∀ z ∈ Z, dist (jets L A z + times (w z) (jet L p z)) (H z) < ε) ∧
        (∀ z ∈ below Z a, ‖jet L p z‖ < δ) := by
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨u,v,_,hv,hu',hv',A,p,hA,hp⟩ := half_seq hk hV hH hcb hz (half_pos he)
  rw [add_halves] at hv'
  obtain ⟨v',hv1,hv2,hv3,hv4⟩ := patch hV hv hac he hv'
  refine ⟨v',hv1,hv2,hv3,fun w hw hw' δ hd => ?_⟩
  have hkc := below_compact hk c
  have hW : ∀ᶠ n in atTop, ∀ z ∈ below Z c, ‖times (w z) (jet L (p n) z) -
      times (v z) (jet L (p n) z)‖ < ε/4 := by
    apply compact_zero hkc (by positivity : 0 < ε/4)
    intro z hz
    have ht := (hw.mono (show below Z c ⊆ Z from inter_subset_left) z hz).tendsto.comp
      (show Tendsto Prod.snd (atTop ×ˢ 𝓝[below Z c] z : Filter (ℕ × ℂ)) (𝓝[below Z c] z) from
        tendsto_snd)
    have le : atTop ×ˢ 𝓝[below Z c] z ≤ around z := Filter.prod_mono le_rfl nhdsWithin_le_nhds
    have hlim := times_cont.continuousAt.tendsto.comp (ht.prodMk_nhds ((hp z hz).mono_left le))
    simpa only [Function.comp_def,times_zero,sub_zero] using
      hlim.sub ((small_times hv hp z hz).mono_left le)
  have hA' := hA.uniform hk (Subset.refl _) (show 0 < ε/4 by positivity)
  obtain ⟨n,hn,hn',hn''⟩ := (hA'.and (hW.and (hp.uniform hkc (Subset.refl _) hd))).exists
  refine ⟨A n,p n,fun z h => ?_,fun z h => hn'' z ⟨h.1,le_trans h.2 hac.le⟩⟩
  have h0 : dist (times (w z) (jet L (p n) z)) (times (v z) (jet L (p n) z)) < ε/4 := by
    rcases le_or_gt z.im c with hl|hl
    · rw [dist_eq_norm]
      exact hn' z ⟨h,hl⟩
    · rw [hw' z h (hac.trans hl),hv4 z hl.le,dist_self]; positivity
  have h1 := dist_triangle (jets L (A n) z + times (w z) (jet L (p n) z))
    (jets L (A n) z + times (v z) (jet L (p n) z)) (H z)
  rw [dist_add_left] at h1
  have h2 := dist_triangle (jets L (A n) z + times (v z) (jet L (p n) z)) (u z) (H z)
  have h3 := hn z h
  rw [← dist_eq_norm] at h3
  linarith [hu' z h]


theorem ext_col {X : Type u} [TopologicalSpace X] [NormalSpace X] {Y : Type*}
    [TopologicalSpace Y] {e : Y → X} (he : Topology.IsClosedEmbedding e)
    {f : Y → Col L m} (hf : Continuous f) :
    ∃ g : X → Col L m, Continuous g ∧ ∀ y, g (e y) = f y := by
  have : TietzeExtension.{u} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨g,hg⟩ := (⟨f,hf⟩ : C(Y,Col L m)).exists_extension he
  exact ⟨g,g.continuous,fun y => DFunLike.congr_fun hg y⟩

theorem extend_on (hk : IsClosed Z) (hv : ContinuousOn v Z) :
    ∃ f, Continuous f ∧ EqOn f v Z := by
  obtain ⟨g,hg,h⟩ := ext_col hk.isClosedEmbedding_subtypeVal hv.domRestrict
  exact ⟨g,hg,fun z hz => h ⟨z,hz⟩⟩

theorem half_on (hk : IsCompact Z) (hV : ContinuousOn V Z) (hH : ContinuousOn H Z)
    (hab : a < b) (hz : ∀ z ∈ Z, z.im ≤ b → H z = 0) (he : 0 < ε) :
    ∃ v : ℂ → Col L m, Continuous v ∧ (∀ z ∈ Z, dist (v z) (V z) < ε) ∧
      (∀ z ∈ Z, z.im ≤ a → v z = V z) ∧
      ∀ w : ℂ → Col L m, ContinuousOn w Z → (∀ z ∈ Z, a < z.im → w z = v z) →
      ∀ δ > 0, ∃ (A : Pol m) (p : Polynomial ℂ),
        (∀ z ∈ Z, dist (jets L A z + times (w z) (jet L p z)) (H z) < ε) ∧
        (∀ z ∈ below Z a, ‖jet L p z‖ < δ) := by
  obtain ⟨V',hv,hv'⟩ := extend_on hk.isClosed hV
  obtain ⟨H',hh,hh'⟩ := extend_on hk.isClosed hH
  obtain ⟨v,hv1,hv2,hv3,h⟩ := half_mux hk hv hh hab
    (fun z h hi => (hh' h).trans (hz z h hi)) he
  refine ⟨v,hv1,fun z h => (hv' h) ▸ hv2 z h,fun z h hi => (hv3 z hi).trans (hv' h),
    fun w hw hw' δ hd => ?_⟩
  obtain ⟨A,p,hA,hp⟩ := h w hw hw' δ hd
  exact ⟨A,p,fun z hy => (hh' hy) ▸ hA z hy,hp⟩

end Trunc
end Ensemble

