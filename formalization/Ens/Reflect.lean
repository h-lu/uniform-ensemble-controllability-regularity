module

public import Ens.HalfGeneric

/-! Reflection of complex targets and removal of a small residual near the real axis. -/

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

variable {G H : ℝ → ℝ → ℂ} {h : ℝ → ℂ}

variable {ρ : Prop}

variable {y : Dir ρ Z L m} {H : C(Z,Col L m)}

def mir (h : SymSet ρ Z) (hρ : ρ) (z : Z) : Z := ⟨conj z.val,h hρ z z.2⟩

theorem mir_cont (h : SymSet ρ Z) (hρ : ρ) : Continuous (mir h hρ) :=
  (continuous_star.comp continuous_subtype_val).subtype_mk _

@[simp] theorem mir_mir (h : SymSet ρ Z) (hρ : ρ) (z : Z) :
    mir h hρ (mir h hρ z) = z :=
  Subtype.ext (star_star z.val)

def reflect (h : SymSet ρ Z) (hρ : ρ) (H : C(Z,Col L m)) : C(Z,Col L m) :=
  ⟨fun z => star (H (mir h hρ z)), continuous_star.comp (H.continuous.comp (mir_cont h hρ))⟩

theorem CanApprox.of_reflect (h : SymSet ρ Z) (hρ : ρ)
    (hh : CanApprox ∅ y (reflect h hρ H)) : CanApprox ∅ y H := by
  intro ε he
  obtain ⟨A,c,_,hA⟩ := hh _ he
  let d : C(ℂ,Jet L) := ⟨fun z => star (c (conj z)),
    continuous_star.comp (c.continuous.comp continuous_star)⟩
  let B : Pol m := fun j => (A j).map (starRingEnd ℂ)
  refine ⟨B,d,eqOn_empty _ _,fun z => ?_⟩
  have hf := hA (mir h hρ z)
  have hg : mixMap y B d z = star (mixMap y A c (mir h hρ z)) := by
    have h1 := star_jets (L := L) A (conj z.val)
    rw [starRingEnd_self_apply] at h1
    simp only [mixMap,mix,ContinuousMap.coe_mk,star_add,d]
    rw [← star_times,y.2 hρ z (mir h hρ z) rfl,star_star]
    exact congrArg (fun x => x + times (y.val z) (d z.val)) h1
  rw [hg]
  simp only [reflect,ContinuousMap.coe_mk,mir_mir] at hf
  rwa [← dist_star_star,star_star]

theorem CanApprox.mix (y : Dir ρ Z L m) (A : Pol m) (c : C(ℂ,Jet L)) :
    CanApprox ∅ y (mixMap y A c) :=
  fun _ he => ⟨A,c,eqOn_empty _ _,fun z => by rwa [dist_self]⟩

variable [CompactSpace Z]

theorem tube (h : ∀ z ∈ axis Z, ‖H z‖ < ε) :
    ∃ δ > 0, ∀ z : Z, |z.val.im| ≤ δ → ‖H z‖ < ε := by
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ (univ : Set Z), |z.val.im| ≤ δ → ‖H z‖ < ε := by
    apply compact_eventually isCompact_univ
    intro z _
    by_cases hz : z.val.im = 0
    · have h1 : ‖H z‖ < ε := h z hz
      filter_upwards [(tendsto_snd.mono_right nhdsWithin_le_nhds).eventually
        (H.continuous.norm.continuousAt.eventually (gt_mem_nhds h1))] with i hi
      exact fun _ => hi
    · have h1 : (0:ℝ) < |z.val.im| := abs_pos.mpr hz
      obtain ⟨a,ha,ha'⟩ := exists_between h1
      have ht := ((Complex.continuous_im.comp (continuous_subtype_val (p := (· ∈ Z)))).abs.tendsto
        z).eventually (lt_mem_nhds ha')
      filter_upwards [(tendsto_snd.mono_right nhdsWithin_le_nhds).eventually ht,
        tendsto_fst.eventually (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha))] with i hi hi'
      exact fun h => False.elim ((lt_trans hi' hi).not_ge h)
  obtain ⟨δ,hδ,hδ'⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ',fun z => hδ z (mem_univ _)⟩

def cutMap (χ : C(ℝ,ℝ)) (s : ℝ) (H : C(Z,Col L m)) : C(Z,Col L m) :=
  ⟨fun z => χ (s * z.val.im) • H z,
    (χ.continuous.comp (continuous_const.mul
      (Complex.continuous_im.comp continuous_subtype_val))).smul H.continuous⟩

theorem cut_axis (h : SymSet ρ Z) (hρ : ρ) (hh : ∀ z ∈ axis Z, ‖H z‖ < ε)
    (he : 0 < ε) :
    ∃ U V : C(Z,Col L m), U ∈ Upper ρ Z L m ∧ reflect h hρ V ∈ Upper ρ Z L m ∧
      ∀ z, dist ((U+V) z) (H z) < ε := by
  obtain ⟨δ,hd,hδ⟩ := tube hh
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := δ/2))
    (isClosed_Ici (a := δ)) (disjoint_left.mpr fun _ hx hy =>
      (half_lt_self hd).not_ge (le_trans hy hx))
  refine ⟨cutMap χ 1 H,cutMap χ (-1) H,⟨_,fun _ => half_pos hd,fun z hz => ?_⟩,
    ⟨_,fun _ => half_pos hd,fun z hz => ?_⟩,fun z => ?_⟩
  · simp [cutMap,h0 hz]
  · simp [reflect,mir,cutMap,h0 hz]
  · simp only [ContinuousMap.add_apply,cutMap,ContinuousMap.coe_mk,one_mul,neg_one_mul]
    have hp := hχ z.val.im
    have hm := hχ (-z.val.im)
    have h0p : z.val.im ≤ 0 → χ z.val.im = 0 :=
      fun hz => h0 (hz.trans (half_pos hd).le)
    have h0m : 0 ≤ z.val.im → χ (-z.val.im) = 0 :=
      fun hz => h0 ((neg_nonpos.mpr hz).trans (half_pos hd).le)
    rw [dist_eq_norm,← add_smul,show ∀ a : ℝ, a • H z - H z = (a-1) • H z by intro a; rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    by_cases hé : |z.val.im| ≤ δ
    · have hle : |χ z.val.im + χ (-z.val.im) - 1| ≤ 1 := by
        rw [abs_le]
        rcases le_total 0 z.val.im with hx|hx
        · rw [h0m hx]; constructor <;> linarith [hp.1,hp.2]
        · rw [h0p hx]; constructor <;> linarith [hm.1,hm.2]
      exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans_lt (hδ z hé)
    · rw [not_le,lt_abs] at hé
      rcases hé with h'|h'
      · simp [h0m (hd.trans h').le,h1 h'.le,he]
      · simp [h0p (by linarith),h1 h'.le,he]


theorem unrestricted_generic (hs : SymSet ρ Z) :
    ∀ᶠ y : Dir ρ Z L m in residual _, ∀ H, CanApprox ∅ y H := by
  filter_upwards [upper_generic hs,axis_generic] with y hu ha
  intro H
  by_cases hρ : ρ
  · intro ε he
    obtain ⟨A,c,hA⟩ := AxisAll.approx ha H (half_pos he)
    let W := mixMap y A c
    have hres (z) (hz : z ∈ axis Z) : ‖(H-W) z‖ < ε/2 := by
      rw [ContinuousMap.sub_apply,← dist_eq_norm,dist_comm]
      exact hA _ hz
    obtain ⟨U,V,hU,hV,h⟩ := cut_axis hs hρ hres (half_pos he)
    have hv := CanApprox.of_reflect hs hρ (hu _ hV)
    obtain ⟨B,b,hb,hB⟩ := (((hu _ hU).add hv).add
      (CanApprox.mix y A c)) _ (half_pos he)
    refine ⟨B,b,hb,fun z => (dist_triangle _ _ _).trans_lt
      ((add_lt_add (hB z) ?_).trans_eq (add_halves _))⟩
    rw [ContinuousMap.add_apply,← dist_sub_right _ _ (mixMap y A c z),add_sub_cancel_right]
    exact h z
  · apply hu
    have hk := (isCompact_range (Complex.continuous_im.comp
      (continuous_subtype_val (p := (· ∈ Z))))).bddBelow
    obtain ⟨b,hb⟩ := hk
    refine ⟨b-1,fun h => (hρ h).elim,fun z hz => ?_⟩
    have he : b ≤ z.val.im := hb (mem_range_self z)
    linarith

end Trunc
end Ensemble

