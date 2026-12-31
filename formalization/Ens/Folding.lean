module

public import Ens.FullNear
public import Ens.Bands

/-! Connectedness after adjoining a bounded segment of the real axis. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ComplexConjugate
variable {A K U V : Set ℂ} {z w : ℂ} {r : ℝ}

def foldUp (z : ℂ) : ℂ := ⟨z.re,|z.im|⟩

def gap (K : Set ℂ) (z : ℂ) := if K.Nonempty then infDist z K / 2 else 1

def liftUp (K : Set ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re,max |z.im| (min r (gap K (foldUp z)))⟩

theorem foldUp_cont : Continuous foldUp :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk Complex.continuous_im.abs)

theorem liftUp_cont (K : Set ℂ) (r : ℝ) : Continuous (liftUp K r) := by
  have hc : Continuous (gap K) := by
    unfold gap
    split
    · exact (continuous_infDist_pt _).div_const _
    exact continuous_const
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.abs.max
      (continuous_const.min (hc.comp foldUp_cont))))

theorem liftUp_fixed (hr : 0 < r) (hz : r ≤ z.im) :
    liftUp K r z = z := by
  unfold liftUp
  rw [abs_of_pos (hr.trans_le hz),max_eq_left ((min_le_left _ _).trans hz)]

theorem foldUp_out (hs : ∀ z ∈ K, conj z ∈ K) (hz : z ∈ Kᶜ) : foldUp z ∈ Kᶜ := by
  rcases le_total 0 z.im with h|h
  · simpa only [foldUp,abs_of_nonneg h] using! hz
  have he : foldUp z = conj z := by simp [foldUp,abs_of_nonpos h]; rfl
  rw [he]
  exact fun h => hz (by simpa using hs _ h)

theorem liftUp_out (hk : IsClosed K) (hs : ∀ z ∈ K, conj z ∈ K) (hr : 0 < r)
    (hz : z ∈ Kᶜ) : liftUp K r z ∈ Kᶜ ∩ {z | 0 < z.im} := by
  have hf := foldUp_out hs hz
  have hi (hne : K.Nonempty) : 0 < infDist (foldUp z) K :=
    (infDist_pos_iff_notMem_closure hne).mp (by rwa [hk.closure_eq])
  have hp : 0 < gap K (foldUp z) := by
    unfold gap
    split
    · exact half_pos (hi ‹_›)
    exact zero_lt_one
  refine ⟨fun h => ?_,lt_of_lt_of_le (lt_min hr hp) (le_max_right _ _)⟩
  have hn := hi ⟨_,h⟩
  have he := infDist_le_dist_of_mem (x := foldUp z) h
  rw [Complex.dist_eq_re_im] at he
  simp only [foldUp,liftUp,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_add,Real.sqrt_sq_eq_abs] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))] at he
  let x := infDist (foldUp z) K
  have h1 : gap K (foldUp z) = x/2 := by rw [gap,ite_eq_left (show K.Nonempty from ⟨_,h⟩)]
  change x ≤ -(|z.im| - max |z.im| (min r (gap K (foldUp z)))) at he
  rw [h1] at he
  change 0 < x at hn
  rcases le_total |z.im| (min r (x/2)) with h'|h'
  · rw [max_eq_right h'] at he
    linarith [abs_nonneg z.im,min_le_right r (x/2)]
  · rw [max_eq_left h'] at he
    linarith

theorem upper_preconn (hk : IsClosed K) (hs : ∀ z ∈ K, conj z ∈ K)
    (hc : IsConnected Kᶜ) : IsPreconnected (Kᶜ ∩ {z | 0 < z.im}) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let r := min x.im y.im
  have hr : 0 < r := lt_min hx.2 hy.2
  refine ⟨liftUp K r '' Kᶜ,fun _ ⟨z,hz,e⟩ => e ▸ liftUp_out hk hs hr hz,
    ⟨x,hx.1,liftUp_fixed hr (min_le_left _ _)⟩,⟨y,hy.1,liftUp_fixed hr (min_le_right _ _)⟩,
    hc.isPreconnected.image _ (liftUp_cont _ _).continuousOn⟩


theorem nonreal_dense : Dense {z : ℂ | z.im ≠ 0} := by
  have he : {z : ℂ | z.im = 0} = Curves.bands univ 0 {0} := by
    ext z; simp [Curves.bands,Curves.transverse]
  change Dense {z : ℂ | z.im = 0}ᶜ
  rw [dense_iff_closure_eq,closure_compl,he,Curves.graph_empty,compl_empty]

theorem adjoin_axis (hk : IsCompact K) (hs : ∀ z ∈ K, conj z ∈ K) (hc : IsConnected Kᶜ)
    (ha : IsCompact A) (hA : ∀ z ∈ A, z.im = 0) :
    IsConnected (K ∪ A)ᶜ := by
  obtain ⟨R,hR⟩ := (hk.union ha).isBounded.subset_closedBall 0
  let U := Kᶜ ∩ {z | 0 < z.im}
  let V := conj '' U
  let W := (closedBall (0:ℂ) R)ᶜ
  have hu : IsPreconnected U := upper_preconn hk.isClosed hs hc
  have hv : IsPreconnected V := hu.image _ continuous_star.continuousOn
  have hw : IsConnected W := outside_disk R
  let w := ((|R|+1:ℝ):ℂ) * Complex.I
  have hw' : w ∈ W := by
    intro h
    rw [mem_closedBall_zero_iff] at h
    unfold w at h
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
    linarith [le_abs_self R]
  have he : W ⊆ (K ∪ A)ᶜ := compl_subset_compl.mpr hR
  have hwU : w ∈ U := ⟨fun h => he hw' (.inl h),by
    change 0 < w.im; simp [w]; positivity⟩
  have hcw : conj w ∈ W := by
    simpa only [W,mem_compl_iff,mem_closedBall_zero_iff,Complex.norm_conj] using! hw'
  have h1 : IsPreconnected (W ∪ U ∪ V) :=
    (hw.isPreconnected.union w hw' hwU hu).union (conj w) (.inl hcw) (mem_image_of_mem _ hwU) hv
  refine ⟨⟨w,he hw'⟩,h1.subset_closure ?_ ?_⟩
  · refine union_subset (union_subset he (fun z hz h => h.elim hz.1 (fun ha =>
      (show 0 < z.im from hz.2).ne' (hA z ha)))) ?_
    rintro _ ⟨z,hz,rfl⟩ h
    rcases h with h|h
    · exact hz.1 (by simpa using hs _ h)
    · have ht := hA _ h
      rw [Complex.conj_im] at ht
      exact (show 0 < z.im from hz.2).ne' (neg_eq_zero.mp ht)
  · have h2 := (hk.union ha).isClosed.isOpen_compl.inter_closure
      (t := {z : ℂ | z.im ≠ 0})
    rw [nonreal_dense.closure_eq,inter_univ] at h2
    refine h2.trans (closure_mono ?_)
    rintro z ⟨hz,hi⟩
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hi) with h|h
    · exact .inr ⟨conj z,⟨fun hy => hz (.inl (by simpa using hs _ hy)),
        show 0 < (conj z).im by simpa using h⟩,star_star z⟩
    · exact .inl (.inr ⟨fun hy => hz (.inl hy),h⟩)

theorem adjoin_thin (hk : IsClosed K) (hi : interior K = ∅)
    (hA : ∀ z ∈ A, z.im = 0) : interior (K ∪ A) = ∅ := by
  have hd : Dense Kᶜ := by rw [dense_iff_closure_eq,closure_compl,hi,compl_empty]
  have ha : Dense Aᶜ := fun z => closure_mono (show {z : ℂ | z.im ≠ 0} ⊆ Aᶜ from
    fun z hz h => hz (hA z h)) (nonreal_dense z)
  have he : Dense (K ∪ A)ᶜ := by
    rw [compl_union]
    exact hd.inter_of_isOpen_left ha hk.isOpen_compl
  have hg := he.closure_eq
  rw [closure_compl] at hg
  exact compl_injective (by rw [hg,compl_empty])

end Ensemble

