module

public import Ens.Switch

/-! Finite transition sets by continuation in the transverse coordinate. -/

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

def Fits (τ : ℂ → ℝ) (Z : Set ℂ) (v : ℂ → Col L m) (ε : ℝ)
    (P : Pol m) (t : ℝ) :=
  ∀ z ∈ Z, τ z = t → dist (jets L P z) (v z) < ε

theorem fits_open (hk : IsCompact Z) (hc : Continuous τ) (hv : Continuous v) (P : Pol m) :
    IsOpen {t | Fits τ Z v ε P t} := by
  have h := (hk.inter_right (isClosed_le continuous_const ((jets_cont L P).dist hv)
    (f := fun _ => ε))).image hc
  convert h.isClosed.isOpen_compl using 1
  ext
  simp [Fits,← not_le]
  tauto

def Reach (τ : ℂ → ℝ) (Z : Set ℂ) (v : ℂ → Col L m) (ε a : ℝ) (T : Set ℝ) :=
  {t : ℝ | ∃ b > t, ∃ S : Set ℝ, S.Finite ∧ S ⊆ Ioi a \ T ∧ ∀ U : Set ℝ,
    IsOpen U → S ⊆ U → ∃ f, Model τ U L f ∧
      ∀ z ∈ Z, τ z ≤ b → dist (f z) (v z) < ε}

theorem reach_open : IsOpen (Reach τ Z v ε a T) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  obtain ⟨b,hb,h⟩ := ht
  exact mem_of_superset (gt_mem_nhds hb) (fun _ hx => ⟨b,hx,h⟩)

theorem reach_start (h : a < b) (P : Pol m)
    (hp : ∀ z ∈ Z, τ z ≤ b → dist (jets L P z) (v z) < ε) :
    ∀ t ≤ a, t ∈ Reach τ Z v ε a T :=
  fun _ ht => ⟨b,ht.trans_lt h,∅,finite_empty,empty_subset _,fun _ _ _ =>
    ⟨_,Model.poly P,hp⟩⟩

theorem reach_attach {c l r : ℝ} (P : Pol m) (hp : ∀ y ∈ Ioo l r, Fits τ Z v ε P y)
    (hs : S.Finite) (hst : S ⊆ Ioi a \ T)
    (hfit : ∀ U : Set ℝ, IsOpen U → S ⊆ U → ∃ f, Model τ U L f ∧
      ∀ z ∈ Z, τ z ≤ b → dist (f z) (v z) < ε)
    (hac : a < c) (hct : c ∉ T) (hl : l < c) (hb : c < b) (ht : t < r) :
    t ∈ Reach τ Z v ε a T := by
  obtain ⟨r',hr',hr⟩ := exists_between ht
  refine ⟨r',hr',insert c S,hs.insert c,insert_subset ⟨hac,hct⟩ hst,fun U hu hU => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hfit U hu ((subset_insert c S).trans hU)
  obtain ⟨θ,hθ,hθ',h0,h1⟩ := switch_exists hu (hU (mem_insert _ _)) hl hb
  refine ⟨_,(hf.scale hθ.rev).add (Model.atom hθ P),fun z hz hzr => ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  by_cases hzl : τ z ≤ l
  · simpa only [h0 _ hzl,sub_zero,one_smul,zero_smul,add_zero] using!
      hf' z hz (hzl.trans (hl.trans hb).le)
  have hpz := hp _ ⟨lt_of_not_ge hzl,hzr.trans_lt hr⟩ z hz rfl
  by_cases hzb : b ≤ τ z
  · simpa only [h1 _ hzb,sub_self,one_smul,zero_smul,zero_add] using! hpz
  exact convex_ball (v z) ε (hf' z hz (le_of_not_ge hzb)) hpz
    (sub_nonneg.mpr (hθ' _).2) (hθ' _).1 (sub_add_cancel _ _)

theorem reach_all (hk : IsCompact Z) (hc : Continuous τ) (hv : Continuous v)
    (ht : T.Finite) (h0 : ∀ t ≤ a, t ∈ Reach τ Z v ε a T)
    (hp : ∀ t, ∃ P, Fits τ Z v ε P t) : ∀ t, t ∈ Reach τ Z v ε a T := by
  have hr : (univ : Set ℝ) ⊆ Reach τ Z v ε a T := by
    apply isPreconnected_univ.subset_of_closure_inter_subset reach_open
      ⟨a,mem_univ _,h0 a le_rfl⟩
    rintro t ⟨ht',_⟩
    rcases le_or_gt t a with h | h
    · exact h0 t h
    obtain ⟨P,hP⟩ := hp t
    obtain ⟨l,r,⟨hl,hr⟩,hpr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((fits_open hk hc hv P).mem_nhds hP)
    obtain ⟨u,hu,b,hb,S,hs,hst,hfit⟩ := mem_closure_iff_nhds.mp ht' (Ioi (max a l))
      (lt_mem_nhds (max_lt h hl))
    obtain ⟨c,⟨hc',hcb⟩,hct⟩ := (Ioo_infinite (lt_trans hu hb)).exists_notMem_finite ht
    exact reach_attach P (fun _ hy => hpr hy) hs hst hfit ((max_lt_iff.mp hc').1)
      hct ((max_lt_iff.mp hc').2) hcb hr
  exact fun _ => hr (mem_univ _)


def Approximates (τ : ℂ → ℝ) (Z : Set ℂ) (v : ℂ → Col L m) (ε : ℝ) (S : Set ℝ) :=
  ∀ U : Set ℝ, IsOpen U → S ⊆ U → ∃ f, Model τ U L f ∧ ∀ z ∈ Z, dist (f z) (v z) < ε

theorem GoodLevels.subdivide (h : GoodLevels L J φ) (hk : IsCompact Z) (hc : Continuous φ)
    (hj : ∀ z ∈ Z, z.re ∈ J) (hv : Continuous v) (he : 0 < ε) (ht : T.Finite)
    (h0 : ∀ t ≤ a, t ∈ Reach (transverse φ) Z v ε a T) :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ Ioi a \ T ∧ Approximates (transverse φ) Z v ε S := by
  have hfit : ∀ t, ∃ P, Fits (transverse φ) Z v ε P t := by
    intro t
    obtain ⟨P,hP⟩ := h.columns t hv he
    exact ⟨P,fun z hz => hP z (hj z hz)⟩
  obtain ⟨r,hr⟩ := (hk.image (transverse_cont hc)).bddAbove
  obtain ⟨b,hb,S,hs,hst,hv⟩ := reach_all hk (transverse_cont hc) hv ht h0 hfit r
  refine ⟨S,hs,hst,fun U hu hU => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hv U hu hU
  exact ⟨f,hf,fun z hz => hf' z hz ((hr (mem_image_of_mem _ hz)).trans hb.le)⟩

theorem GoodLevels.split (h : GoodLevels L J φ) (hk : IsCompact Z) (hc : Continuous φ)
    (hj : ∀ z ∈ Z, z.re ∈ J) (hv : Continuous v) {w : ℂ → Col L m} (hw : Continuous w)
    (he : 0 < ε) (hab : a < b) (h0 : ∀ z ∈ Z, transverse φ z ≤ b → v z = 0) :
    ∃ S T : Set ℝ, S.Finite ∧ T.Finite ∧ Disjoint S (T ∪ Iic a) ∧
      Approximates (transverse φ) Z v ε S ∧ Approximates (transverse φ) Z w ε T := by
  obtain ⟨S,hs,hs',hsv⟩ := h.subdivide hk hc hj hv he finite_empty
    (reach_start hab 0 (by intro z hz h; simpa [h0 z hz h] using he))
  obtain ⟨r,hr⟩ := (hk.image (transverse_cont hc)).bddBelow
  obtain ⟨T,ht,ht',htw⟩ := h.subdivide hk hc hj hw he hs
    (reach_start (show r-2 < r-1 by linarith) 0 (by
      intro z hz h
      have hr' : r ≤ transverse φ z := hr (mem_image_of_mem _ hz)
      linarith))
  refine ⟨S,T,hs,ht,disjoint_left.mpr fun x hx h => ?_,hsv,htw⟩
  exact h.elim (fun ht => (ht' ht).2 hx) ((hs' hx).1.not_ge)

end Trunc
end Ensemble

