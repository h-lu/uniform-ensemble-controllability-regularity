module

public import Ens.Truncate
public import Ens.TraceGraph

/-! Normalized jet approximation on every level of one transverse coordinate. -/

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

def GoodLevels (L : ℕ) (J : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (v : ℂ → Jet L), Continuous v → ∀ ε : ℝ, 0 < ε →
    ∃ P : Polynomial ℂ, ∀ z : ℂ, z.re ∈ J → transverse φ z = t → dist (jet L P z) (v z) < ε

theorem of_trace_dense [CompactSpace J] (f : C(J,ℝ))
    (hf : f ∈ traceFamily J L) (hc : Continuous φ) (heq : ∀ x : J, φ x = f x) :
    GoodLevels L J φ := by
  intro t v hv ε he
  let v' (i : Fin L) : C(J,ℂ) :=
    ⟨fun x => v (lifted φ t x) i * i.val.factorial,
      ((continuous_apply i).comp (hv.comp ((lifted_cont hc t).comp continuous_subtype_val))).mul
        continuous_const⟩
  obtain ⟨P,hP⟩ := hf.exists_dist_lt v' he
  refine ⟨taylor (-(t:ℂ)*Complex.I) P,fun z hz ht => ?_⟩
  let x : J := ⟨z.re,hz⟩
  have h1 : z + -(t:ℂ) * Complex.I = track f x := by
    have h := heq x
    change φ z.re = _ at h
    change z.im - φ z.re = t at ht
    apply Complex.ext <;> simp [track,x] ; change z.im + -t = f x; linarith
  have h2 : lifted φ t x = z := by rw [← ht]; exact lift_transverse φ z
  rw [jet_taylor,h1,dist_eq_norm,pi_norm_lt_iff he]
  intro i
  have h := (traces_lt he).mp hP i x
  rw [dist_comm,dist_eq_norm] at h
  change ‖(pd i.val P).eval (track f x) - v (lifted φ t x) i * i.val.factorial‖ < ε at h
  rw [h2] at h
  have hn : (i.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  rw [Pi.sub_apply,jet_pd,div_sub' hn,mul_comm _ (v z i),norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos i.val)).trans_lt h

theorem good_exists (L) (hk : IsCompact J) (hv : Convex ℝ J) (h0 : 0 ∈ J) (he : 0 < ε) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ x, |φ x| < ε) ∧ GoodLevels L J φ := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hk
  obtain ⟨f,hf,h⟩ := (trace_dense hv h0 L).exists_dist_lt 0 he
  have h' : ∀ x, f x ∈ Ioo (-ε) ε := fun x => abs_lt.mp (by
    simpa [Real.dist_eq] using (ContinuousMap.dist_lt_iff he).mp h x)
  obtain ⟨g,hg,hgf⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding h'
    ⟨0,neg_lt_zero.mpr he,he⟩ hk.isClosed.isClosedEmbedding_subtypeVal
  exact ⟨g,g.continuous,fun x => abs_lt.mpr (hg x),
    of_trace_dense f hf g.continuous (congrFun hgf)⟩

theorem GoodLevels.columns (h : GoodLevels L J φ)
    (t : ℝ) {v : ℂ → Col L m} (hv : Continuous v) (he : 0 < ε) :
    ∃ P : Pol m, ∀ z : ℂ, z.re ∈ J → transverse φ z = t → dist (jets L P z) (v z) < ε := by
  choose P hP using fun i : Fin m => h t (fun z => v z i) ((continuous_apply i).comp hv) ε he
  refine ⟨P,fun z hz ht => ?_⟩
  rw [dist_eq_norm,pi_norm_lt_iff he]
  intro i
  have hi := hP i z hz ht
  rw [dist_eq_norm] at hi
  exact hi

