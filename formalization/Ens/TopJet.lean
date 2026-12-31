module

public import Ens.JetRing
public import Ens.Growth

/-! Extracting scalar coefficients from a regular matrix and its jet stack. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Module
variable {d m j s l : ℕ} {U V : Set ℂ} {z : ℂ}

variable {α : ℝ} {K Q : Set ℂ}

def entryRows (A : ℂ → Mat ℂ d m) : RowField d m := fun i b z => A z i b

theorem regular_smooth {A : ℂ → Mat ℂ d m} (h : Regular Q s α (Q.domRestrict A)) :
    ContDiffOn ℝ s A (interior Q) := by
  obtain ⟨U,_,hU,g,hg,hg',_⟩ := h
  exact (hg'.mono (interior_subset.trans hU)).congr fun x hx =>
    (hg ⟨x,interior_subset hx⟩).symm

def partialGather {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℕ)
    (L : E →L[ℝ] ℂ) : (ℂ [×s]→L[ℝ] E) →L[ℝ] (Directions s → ℂ) :=
  ContinuousLinearMap.pi fun v => L.comp (jetAt v)

theorem dbJ_lip_of_iterated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (L : E →L[ℝ] ℂ) (ho : IsOpen U) (hg : ContDiffOn ℝ s g U)
    (hKU : K ⊆ U) {C : ℝ≥0} (hl : LipschitzOnWith C (iteratedFDeriv ℝ s g) K) :
    ∃ B, LipschitzOnWith B (dbJ s (L ∘ g)) K := by
  have hp := ((dbEval s).lipschitzWith.comp_lipschitzOnWith
    ((partialGather s L).lipschitzWith.comp_lipschitzOnWith hl))
  refine ⟨_,lip_copy hp (fun z hz => ?_)⟩
  rw [dbJ_eq_eval ho (L.contDiff.comp_contDiffOn hg) le_rfl (hKU hz)]
  simp_rw [partial_post L (hg.contDiffAt (ho.mem_nhds (hKU hz))) le_rfl]
  rfl

theorem regular_patch {A : ℂ → Mat ℂ d m} (h : Regular Q s α (Q.domRestrict A))
    (hi : (interior Q).Nonempty) :
    ∃ K, CoeffPatch (interior Q) K ∧ (interior K).Nonempty ∧
      ∀ i b, JetCoeff (interior Q) K s α (entryRows A i b) := by
  have ha := mat_smooth_iff.mp (regular_smooth h)
  obtain ⟨U,ho,hU,g,hg,hg',hh⟩ := h
  obtain ⟨a,hQ⟩ := hi
  have htop : ∃ W : Set ℂ, W ∈ nhds a ∧
      (α = 1 → ∃ L, LipschitzOnWith L (iteratedFDeriv ℝ s g) W) := by
    by_cases he : α = 1
    · obtain ⟨W,hW,haW,_,C,hC⟩ := hh (he.symm ▸ one_pos) a (hU (interior_subset hQ))
      refine ⟨W,hW.mem_nhds haW,fun _ => ⟨C,?_⟩⟩
      simpa only [he,Real.toNNReal_one,holderOnWith_one] using hC
    · exact ⟨univ,Filter.univ_mem,fun e => (he e).elim⟩
  obtain ⟨W,hW,hw⟩ := htop
  obtain ⟨r,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds hQ) hW)
  have hK := hR.trans inter_subset_left
  refine ⟨Metric.closedBall a r,⟨isOpen_interior,hK,isCompact_closedBall _ _,convex_closedBall _ _⟩,
    ⟨a,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩,fun i b =>
      ⟨ha i b,fun he => ?_⟩⟩
  obtain ⟨C,hC⟩ := hw he
  let L : Mat ℂ d m →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i b).toContinuousLinearMap
  obtain ⟨B,hB⟩ := dbJ_lip_of_iterated L ho hg' (hK.trans (interior_subset.trans hU))
    (hC.mono (hR.trans inter_subset_right))
  refine ⟨B,lip_copy hB ((dbJ_congr isOpen_interior ?_ s).mono hK)⟩
  intro z hz
  exact congrArg L (hg ⟨z,interior_subset hz⟩)

theorem JetCoeff.jet (h : CoeffPatch U K) {f : ℂ → ℂ} (hf : JetCoeff U K s α f)
    (hj : k + j ≤ s) : JetCoeff U K k α (dbJ j f) := by
  rcases lt_or_eq_of_le hj with he|he
  · exact jetCoeff_lower h (dbJ_smooth (j := j) (k := k+1) h.opened hf.1 (by omega))
      (Nat.lt_succ_self _)
  · refine ⟨dbJ_smooth h.opened hf.1 hj,?_⟩
    rw [← dbJ_add,he]
    exact hf.2


theorem dep_of_rank {I : Type} [Fintype I] (A : I → Col m)
    (hr : cRank (rowOperator m A) < Fintype.card I) :
    RowDep Finset.univ A := by
  let T := (rowOperator m A).toLinearMap
  have ht : LinearMap.range T < ⊤ := by
    refine lt_of_le_of_ne le_top (fun he => ?_)
    change finrank ℂ (LinearMap.range T) < _ at hr
    rw [he,finrank_top,finrank_fintype_fun_eq_card] at hr
    exact lt_irrefl _ hr
  obtain ⟨L,hL,hT⟩ := (LinearMap.range T).exists_le_ker_of_lt_top ht
  let c := fun i => L (Pi.single i 1)
  have h (v : I → ℂ) : L v = ∑ i, c i * v i := by
    calc
      L v = L (∑ i, Pi.single i (v i)) := congrArg L (Finset.univ_sum_single v).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, ← smul_eq_mul,← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]
  refine ⟨c,?_,?_⟩
  · funext b
    have he : T (Pi.single b 1) = fun i => A i b := by
      funext i
      rw [show T (Pi.single b 1) i = _ from rowOperator_apply A _ _]
      exact dotProduct_single_one (A i) b
    have hz : L (T (Pi.single b 1)) = 0 := hT (LinearMap.mem_range_self _ _)
    rw [he,h] at hz
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hz
  · by_contra! hn
    apply hL
    exact LinearMap.ext fun v => (h v).trans
      (Finset.sum_eq_zero fun i hi => by rw [hn i hi,zero_mul])

theorem jet_relation {F : RowField d m} (h : CoeffPatch U K) (hi : (interior K).Nonempty)
    (hf : ∀ i b, JetCoeff U K s α (F i b)) (hj : j ≤ s)
    (hr : ∀ z ∈ interior K, cRank (stack F j z) < d * (j+1)) :
    ∃ V ⊆ interior K, IsOpen V ∧ V.Nonempty ∧ ∃ c : StackIndex d j → ℂ → ℂ,
      (∀ t, JetCoeff U K (s-j) α (c t)) ∧
      ∀ z ∈ V, (∑ t, c t z • stackRows F j z t) = 0 ∧ ∃ t, c t z ≠ 0 := by
  have hp (f) (hf' : f ∈ jetRing h (s-j) α) : ContinuousOn f (interior K) :=
    (show JetCoeff U K (s-j) α f from hf').1.continuousOn.mono (interior_subset.trans h.sub)
  have hv (t : StackIndex d j) (b : Fin m) : (fun z => stackRows F j z t b) ∈ jetRing h (s-j) α :=
    (hf t.2 b).jet h (j := t.1.val) (by have := t.1.isLt; omega)
  have hd (z) (hz : z ∈ interior K) : RowDep Finset.univ (stackRows F j z) := by
    apply dep_of_rank
    simpa only [stack,StackIndex,Fintype.card_prod,Fintype.card_fin,mul_comm] using hr z hz
  obtain ⟨V,hV,hVo,hVn,c,hc,he⟩ := patch_relation _ _ (stackRows F j) isOpen_interior hi hp hv hd
  exact ⟨V,hV,hVo,hVn,c,hc,fun z hz => ⟨(he z hz).1,by simpa using (he z hz).2⟩⟩

end Ensemble

