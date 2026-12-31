module

public import Ens.Works

/-! Interval continuation through a dense set of permissible transitions. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval
open scoped ComplexConjugate
namespace Selection

variable {E : Type*} [TopologicalSpace E] {P Q : ℝ → E → Prop} {a b c t r : ℝ}
  {u v : E} {J : Set ℝ}

def OpenGraph {T : Type*} [TopologicalSpace T] (P : T → E → Prop) :=
  IsOpen {p : T × E | P p.1 p.2}

theorem OpenGraph.section_open {T : Type*} [TopologicalSpace T] {P : T → E → Prop}
    (h : OpenGraph P) (u) : IsOpen {t | P t u} :=
  IsOpen.preimage (continuous_id.prodMk continuous_const) h

theorem OpenGraph.along {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z] [CompactSpace Z]
    {P : T → E → Prop} (h : OpenGraph P) (g : C(Z,E)) :
    IsOpen {t | ∀ z, P t (g z)} :=
  Primary.all_open (IsOpen.preimage (continuous_fst.prodMk (g.continuous.comp continuous_snd)) h)

def Link (P Q : ℝ → E → Prop) (t : ℝ) := ∀ u v, P t u → P t v →
  ∃ γ : C(I,E), γ 0 = u ∧ (∀ s, P s v → P s (γ 1)) ∧ ∀ i, Q t (γ i)

def Ready (P Q : ℝ → E → Prop) (a : ℝ) (u : E) (r : ℝ) :=
  a ≤ r ∧ ∃ f : C(ℝ,E), f a = u ∧ P r (f r) ∧ ∀ s ∈ Icc a r, Q s (f s)

def Beyond (P Q : ℝ → E → Prop) (a : ℝ) (u : E) : Set ℝ :=
  {t | ∃ r > t, Ready P Q a u r}

theorem beyond_open : IsOpen (Beyond P Q a u) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  obtain ⟨r,hr,h⟩ := ht
  exact mem_of_superset (gt_mem_nhds hr) (fun _ hx => ⟨r,hx,h⟩)

theorem Ready.more (h : Ready P Q a u r) (hp : OpenGraph P)
    (hPQ : ∀ x v, P x v → Q x v) : r ∈ Beyond P Q a u := by
  obtain ⟨ha,f,hf,hr,hs⟩ := h
  obtain ⟨l,t,⟨hl,ht⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hp.section_open _).mem_nhds hr)
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  let g : C(ℝ,E) := ⟨fun s => f (min s r),f.continuous.comp (continuous_id.min continuous_const)⟩
  refine ⟨b,hb,ha.trans hb.le,g,by simpa [g,min_eq_left ha] using hf,
    by simpa [g,min_eq_right hb.le] using h (show b ∈ Ioo l t from ⟨hl.trans hb,hb'⟩),?_⟩
  intro s hx
  rcases le_or_gt s r with hsr|hrs
  · change Q _ (f (min s r))
    rw [min_eq_left hsr]
    exact hs s ⟨hx.1,hsr⟩
  change Q _ (f (min s r))
  rw [min_eq_right hrs.le]
  exact hPQ _ _ (h ⟨hl.trans hrs,hx.2.trans_lt hb'⟩)

theorem insert_path (hq : OpenGraph Q) (ha : a ≤ r) (f : C(ℝ,E))
    (hf : ∀ s ∈ Icc a r, Q s (f s)) (γ : C(I,E)) (hγ : γ 0 = f r)
    (hc : ∀ i, Q c (γ i)) (hr : r < c) (ht : c < t)
    (hl : ∀ s ∈ Icc r c, Q s (f r)) (hu : ∀ s ∈ Icc c t, Q s (γ 1)) :
    ∃ g : C(ℝ,E), g a = f a ∧ g t = γ 1 ∧ ∀ s ∈ Icc a t, Q s (g s) := by
  obtain ⟨l,b,⟨hl',hb'⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((hq.along γ).inter (isOpen_Ioo (a := r) (b := t))).mem_nhds ⟨hc,hr,ht⟩)
  obtain ⟨l',hl₀,hl₁⟩ := exists_between hl'
  obtain ⟨b',hb₀,hb₁⟩ := exists_between hb'
  have hrl : r < l' := (h ⟨hl₀,hl₁.trans hb'⟩).2.1
  have hbt : b' < t := (h ⟨hl'.trans hb₀,hb₁⟩).2.2
  obtain ⟨k,h0,h1,hk⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := l'))
    (isClosed_Ici (a := b')) (disjoint_left.mpr fun _ h h' =>
      (hl₁.trans hb₀).not_ge (h'.trans h))
  let θ : C(ℝ,I) := ⟨fun s => ⟨k s,hk s⟩,k.continuous.subtype_mk _⟩
  have ht0 (s) (hs : s ≤ l') : θ s = 0 := Subtype.ext (h0 hs)
  have ht1 (s) (hs : b' ≤ s) : θ s = 1 := Subtype.ext (h1 hs)
  let g : C(ℝ,E) := ⟨_,f.continuous.if_le (γ.continuous.comp θ.continuous)
    continuous_id (continuous_const (y := r)) fun s h => by
      change s = r at h
      subst s
      exact (congrArg γ (ht0 r hrl.le) |>.trans hγ).symm⟩
  refine ⟨g,by simp [g,ha],by simp [g,(hr.trans ht).not_ge,ht1 t hbt.le],?_⟩
  intro s hs
  change Q s (if s ≤ r then f s else γ (θ s))
  split
  · exact hf s ⟨hs.1,‹_›⟩
  rcases le_or_gt s l' with hsl|hls
  · rw [ht0 s hsl,hγ]
    exact hl s ⟨le_of_not_ge ‹_›,hsl.trans hl₁.le⟩
  rcases le_or_gt b' s with hbs|hsb
  · rw [ht1 s hbs]
    exact hu s ⟨hb₀.le.trans hbs,hs.2⟩
  exact (h ⟨hl₀.trans hls,hsb.trans hb₁⟩).1 _


theorem Ready.extend (h : Ready P Q a u r) (hp : OpenGraph P) (hq : OpenGraph Q)
    (hPQ : ∀ x v, P x v → Q x v) (hd : Dense J)
    (hJ : ∀ t ∈ J, t ∈ Icc a b → Link P Q t)
    (ht : r < t) (ht' : t ≤ b) (hv : ∀ x ∈ Icc r t, P x v) :
    Ready P Q a u t := by
  obtain ⟨ha,f,hf,hr,hs⟩ := h
  obtain ⟨l,t',⟨hl,ht''⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hp.section_open _).mem_nhds hr)
  obtain ⟨c,hc,hrc,hc'⟩ := hd.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min ht ht''))
  obtain ⟨hct,hct'⟩ := lt_min_iff.mp hc'
  have hq' (s) (h : P s (f r)) := hPQ s _ h
  obtain ⟨γ,hγ,hγ',hQ⟩ := hJ c hc ⟨ha.trans hrc.le,hct.le.trans ht'⟩ (f r) v
    (h ⟨hl.trans hrc,hct'⟩) (hv _ ⟨hrc.le,hct.le⟩)
  obtain ⟨g,hg,hg',hg''⟩ := insert_path hq ha f hs γ hγ hQ hrc hct
    (fun s he => hq' _ (h ⟨hl.trans_le he.1,he.2.trans_lt hct'⟩))
    (fun s he => hPQ _ _ (hγ' _ (hv _ ⟨hrc.le.trans he.1,he.2⟩)))
  exact ⟨ha.trans ht.le,g,hg.trans hf,hg' ▸ hγ' _ (hv t (right_mem_Icc.mpr ht.le)),hg''⟩

theorem line (hab : a ≤ b) (hp : OpenGraph P) (hq : OpenGraph Q)
    (hPQ : ∀ x v, P x v → Q x v) (hd : Dense J)
    (hJ : ∀ t ∈ J, t ∈ Icc a b → Link P Q t)
    (hex : ∀ t ∈ Icc a b, ∃ v, P t v) (h0 : P a u) :
    ∃ f : C(ℝ,E), f a = u ∧ ∀ s ∈ Icc a b, Q s (f s) := by
  have hstart : Ready P Q a u a := by
    refine ⟨le_rfl,ContinuousMap.const _ u,rfl,h0,fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    exact hPQ _ _ h0
  have hsub : Icc a b ⊆ Beyond P Q a u := by
    apply isPreconnected_Icc.subset_of_closure_inter_subset beyond_open
      ⟨a,left_mem_Icc.mpr hab,hstart.more hp hPQ⟩
    rintro t ⟨hc,ht⟩
    obtain ⟨v,hv⟩ := hex _ ht
    obtain ⟨l,k,⟨hl,hk⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hp.section_open v).mem_nhds hv)
    obtain ⟨s,hs,r,hr,hR⟩ := mem_closure_iff_nhds.mp hc _ (lt_mem_nhds hl)
    rcases lt_trichotomy t r with ht'|rfl|hr'
    · exact ⟨r,ht',hR⟩
    · exact hR.more hp hPQ
    exact (hR.extend hp hq hPQ hd hJ hr' ht.2 (v := v)
      (fun s hx => h ⟨(hs.trans hr).trans_le hx.1,hx.2.trans_lt hk⟩)).more hp hPQ
  obtain ⟨r,hr,_,f,hf,_,hs⟩ := hsub (right_mem_Icc.mpr hab)
  exact ⟨f,hf,fun s h => hs s ⟨h.1,h.2.trans hr.le⟩⟩

theorem trace_line (hab : a ≤ b) (hp : OpenGraph P) (hq : OpenGraph Q)
    (hPQ : ∀ x v, P x v → Q x v) (hd : Dense J)
    (hJ : ∀ t ∈ J, t ∈ Icc a b → Link P Q t)
    (hex : ∀ t ∈ Icc a b, ∃ v, P t v) :
    ∃ f : C(Icc a b,E), ∀ s : Icc a b, Q s (f s) := by
  obtain ⟨u,h0⟩ := hex a (left_mem_Icc.mpr hab)
  obtain ⟨f,_,hf⟩ := line hab hp hq hPQ hd hJ hex h0
  exact ⟨⟨_,f.continuous.comp continuous_subtype_val⟩,fun s => hf s s.property⟩

end Selection
end Ensemble
