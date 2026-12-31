module

public import Ens.Recovery
public import Ens.GenericRange

/-! Uniform derivative data on a single graph and infinitely many nearby translated graphs. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

namespace Curves

variable [CompactSpace J]

def track (f : C(J,ℝ)) (x : J) : ℂ := ⟨x,f x⟩

omit [CompactSpace J] in
theorem track_cont (f : C(J,ℝ)) : Continuous (track f) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.prodMk f.continuous)

def traceAt (j : ℕ) (P : Polynomial ℂ) (f : C(J,ℝ)) : C(J,ℂ) :=
  ⟨fun x => (pd j P).eval (track f x),(ev_entire _).continuous.comp (track_cont f)⟩

theorem trace_cont (j P) : Continuous (traceAt (J := J) j P) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (ev_entire _).continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_fst.eval continuous_snd)))

def traces (L : ℕ) (P : Polynomial ℂ) (f : C(J,ℝ)) := fun i : Fin L => traceAt i.val P f

theorem traces_cont (L P) : Continuous (traces (J := J) L P) :=
  continuous_pi fun _ => trace_cont _ _

omit [CompactSpace J] in
theorem trace_add (P Q : Polynomial ℂ) (j) (f : C(J,ℝ)) :
    traceAt j (P+Q) f = traceAt j P f + traceAt j Q f := by
  ext x : 1
  simp [traceAt]
  rfl

theorem traces_lt {f g : Fin L → C(J,ℂ)} (he : 0 < ε) :
    dist f g < ε ↔ ∀ i x, dist (f i x) (g i x) < ε := by
  rw [dist_eq_norm,pi_norm_lt_iff he]
  simp only [Pi.sub_apply,← dist_eq_norm,ContinuousMap.dist_lt_iff he]

def traceFamily (J : Set ℝ) [CompactSpace J] (L : ℕ) := {u : C(J,ℝ) |
  DenseRange (fun P => traces L P u)}

theorem graph_single (f : C(J,ℝ)) (g : C(J,ℂ)) (he : 0 < ε) :
    ∃ P : Polynomial ℂ, dist (traceAt j P f) g < ε := by
  have hk : IsCompact J := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨φ,hφ⟩ := f.exists_extension hk.isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨R,hR⟩ := graph_poly hk φ.continuous g he
  obtain ⟨P,hP,_⟩ := poly_primitive_data j R 0 (fun _ => 0)
  refine ⟨P,(ContinuousMap.dist_lt_iff he).mpr fun x => ?_⟩
  change dist ((pd j P).eval (track f x)) _ < ε
  rw [dist_eq_norm,hP,← hφ]
  exact hR x

def restrictTo (J : Set ℝ) {φ : ℝ → ℝ} (hc : Continuous φ) : C(J,ℝ) :=
  ⟨fun x => φ x,hc.comp continuous_subtype_val⟩

theorem smooth_near (f : C(J,ℝ)) {U : Set C(J,ℝ)} (h : U ∈ 𝓝 f) :
    ∃ φ : ℝ → ℝ, ∃ hc : ContDiff ℝ 1 φ, restrictTo J hc.continuous ∈ U := by
  obtain ⟨δ,hd,hh⟩ := Metric.mem_nhds_iff.mp h
  have hk : IsCompact J := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨g,hg⟩ := f.exists_extension hk.isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨φ,hφ,hp,_⟩ := g.continuous.exists_contDiff_approx (n := 1)
    (ε := fun _ => δ) continuous_const (fun _ => hd)
  have hc : ContDiff ℝ 1 φ := by simpa using hφ
  refine ⟨φ,hc,hh ((ContinuousMap.dist_lt_iff hd).mpr fun x => ?_)⟩
  rw [← hg]
  exact hp x

theorem wiggle_tendsto (hc : ContDiff ℝ 1 φ) : Tendsto
    (fun n => restrictTo J (wiggle_smooth hc n).continuous)
      atTop (𝓝 (restrictTo J hc.continuous)) := by
  have hk : IsCompact J := isCompact_iff_compactSpace.mpr inferInstance
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : ∀ᶠ n in atTop, ∀ x ∈ J, ‖wiggle n φ x - φ x‖ < ε := by
    apply compact_zero hk he
    intro x _
    have hs : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[J] x) (𝓝 x) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa only [sub_self] using! (wiggle_lim hc.continuous tendsto_fst hs).sub
      (hc.continuous.continuousAt.tendsto.comp hs)
  filter_upwards [ht] with n hn
  refine (ContinuousMap.dist_lt_iff he).mpr fun x => ?_
  rw [dist_eq_norm]
  exact hn x x.2


theorem Refinement.recovers {Q : ℕ → Polynomial ℂ} (h : Refinement J φ P L Q)
    (hc : ContDiff ℝ 1 φ) (hv : Convex ℝ J) (h0 : 0 ∈ J) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let f := restrictTo J (wiggle_smooth hc n).continuous
      dist (traces L (Q n) f) (traces L P (restrictTo J hc.continuous)) < ε ∧
        dist (traceAt L (Q n) f) 0 < ε := by
  have hk : IsCompact J := isCompact_iff_compactSpace.mpr inferInstance
  refine Eventually.and ?_ ?_
  · simp_rw [traces_lt he]
    apply eventually_all.mpr
    intro i
    have heq : L = i.val+(L-i.val-1)+1 := by omega
    have hi : Refinement J φ P (i.val+(L-i.val-1)+1) Q := heq ▸ h
    filter_upwards [hi.uniform_low hc hk hv h0 he] with n hn
    intro x
    rw [dist_eq_norm]
    exact hn x x.2
  · filter_upwards [h.uniform_high hc hk he] with n hn
    rw [dist_zero_right]
    exact (ContinuousMap.norm_lt_iff _ he).mpr (fun x => hn x x.2)

theorem trace_dense (hv : Convex ℝ J) (h0 : 0 ∈ J) (L : ℕ) :
    Dense (traceFamily J L) := by
  induction L with
  | zero =>
    apply generic_range (traces 0) (traces_cont 0)
    intro u v ε he
    exact ⟨u,by rwa [dist_self],0,(traces_lt he).mpr fun i => Fin.elim0 i⟩
  | succ L ih =>
    apply generic_range (traces (L+1)) (traces_cont _)
    intro u v ε he
    have hp := half_pos he
    let v' := fun i : Fin L => v i.castSucc
    let w := v (Fin.last L)
    obtain ⟨R,hR⟩ := graph_single (j := L) u w hp
    let U := {f : C(J,ℝ) | dist f u < ε ∧ dist (traceAt L R f) w < ε/2}
    have hU : IsOpen U := isOpen_lt (continuous_id.dist continuous_const) continuous_const |>.inter
      (isOpen_lt ((trace_cont L R).dist continuous_const) continuous_const)
    obtain ⟨f,hf,hf'⟩ := ih.inter_open_nonempty U hU ⟨u,by rwa [dist_self],hR⟩
    obtain ⟨P,hP⟩ := hf'.exists_dist_lt (v'-traces L R f) hp
    have h1 : dist (traces L (P+R) f) v' < ε/2 := by
      rw [dist_comm,dist_eq_norm,show traces L (P+R) f = traces L P f + traces L R f from
        funext fun i => trace_add _ _ _ _,add_comm (traces _ P _),← sub_sub]
      rwa [dist_eq_norm] at hP
    let V := {g : C(J,ℝ) | dist (traces L (P+R) g) v' < ε/2}
    have hV : IsOpen V := isOpen_lt ((traces_cont _ _).dist continuous_const) continuous_const
    obtain ⟨φ,hc,hu,hv'⟩ := smooth_near f ((hU.inter hV).mem_nhds ⟨hf,h1⟩)
    have hk : IsCompact J := isCompact_iff_compactSpace.mpr inferInstance
    obtain ⟨Q,hQ⟩ := refine_graph hk hc P L
    let F n := restrictTo J (wiggle_smooth hc n).continuous
    have hf0 : Tendsto F atTop (𝓝 (restrictTo J hc.continuous)) := wiggle_tendsto hc
    have hz := (traces_cont L R).continuousAt.tendsto.comp hf0
    have h2 := (hQ.recovers hc hv h0 (half_pos hp)).and
      (hf0.eventually (hU.mem_nhds hu))
    obtain ⟨n,⟨⟨hn,hn'⟩,hnU⟩,hr⟩ := (h2.and (Metric.tendsto_nhds.mp hz _ (half_pos hp))).exists
    have hlow : dist (traces L (Q n+R) (F n)) v' < ε := by
      refine (dist_triangle _ (traces L (P+R) (restrictTo J hc.continuous)) _).trans_lt ?_
      rw [show ∀ P f, traces L (P+R) f = traces L P f + traces L R f from
        fun P f => funext fun i => trace_add _ _ _ _]
      rw [show traces L (P+R) (restrictTo J hc.continuous) = _ from
        funext fun i => trace_add P R i.val (restrictTo J hc.continuous)]
      refine lt_of_le_of_lt (add_le_add (dist_add_add_le _ _ _ _) le_rfl) ?_
      have hvv : dist (traces L P (restrictTo J hc.continuous) +
          traces L R (restrictTo J hc.continuous)) v' < ε/2 := by
        change dist (traces L (P+R) _) v' < ε/2 at hv'
        rwa [show traces L (P+R) _ = _ from funext fun i =>
          trace_add P R i.val (restrictTo J hc.continuous)] at hv'
      exact (add_lt_add ((add_lt_add hn hr).trans_eq (add_halves _)) hvv).trans_eq (add_halves _)
    have hhigh : dist (traceAt L (Q n+R) (F n)) w < ε := by
      rw [trace_add]
      have hh : dist (traceAt L R (F n)) w < ε/2 := hnU.2
      have hle := dist_add_add_le (traceAt L (Q n) (F n)) (traceAt L R (F n)) 0 w
      rw [zero_add] at hle
      exact hle.trans_lt ((add_lt_add (hn'.trans (half_lt_self hp)) hh).trans_eq (add_halves _))
    refine ⟨F n,hnU.1,Q n+R,(traces_lt he).mpr ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact (ContinuousMap.dist_lt_iff he).mp hhigh
    | cast i => exact (traces_lt he).mp hlow i

end Curves
end Ensemble

