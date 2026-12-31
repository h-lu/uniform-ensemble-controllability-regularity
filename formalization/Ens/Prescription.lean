module

public import Ens.TupleLift

/-! Closed spaces of real or complex tuples with prescribed spectral restrictions. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial Module
open scoped ComplexConjugate
open Ensemble.Trunc

namespace Primary

variable {X : Type u} [MetricSpace X] {n m L k j r : ℕ} {T : Op n} {z w : ℂ}
  {a b : V n} {D : C(X,Square n)} {ε δ : ℝ}

variable {Γ Λ : Set (X × ℂ)} {ρ : Prop} {x : X} {M : ℝ}

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

variable {u v : Col L m} {c : Jet L} {i : Fin m}

variable {F Z Y : Set ℂ} {U : ℂ → Col L m} {B₀ B₁ B₂ : Tuple X n m}

def Preserves (D : C(X,Square n)) (Γ : Set (X × ℂ)) (L : ℕ) (F : Set ℂ)
    (B₀ B : Tuple X n m) :=
  ∀ z ∈ F, ∀ i, B i ≡ B₀ i [SMOD slice D Γ z L]

def family (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (L : ℕ) (F : Set ℂ)
    (B₀ : Tuple X n m) :=
  {B | Fixed ρ _ B ∧ Preserves D Γ L F B₀ B}

abbrev Fam (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (L : ℕ) (F : Set ℂ)
    (B₀ : Tuple X n m) := ↥(family D Γ ρ L F B₀)

section

theorem fixed_closed {E : Type*} [TopologicalSpace E] [T2Space E] [Star E] [ContinuousStar E]
    (ρ) : IsClosed {a : E | Fixed ρ E a} := by
  simp only [Fixed,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq continuous_star continuous_id

theorem family_closed (D : C(X,Square n)) (Γ ρ L F) (B₀ : Tuple X n m) :
    IsClosed (family D Γ ρ L F B₀) := by
  apply (fixed_closed (E := Tuple X n m) ρ).inter (s₂ := {B | Preserves D Γ L F B₀ B})
  simp only [Preserves,SModEq.sub_mem,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun i =>
    (slice_closed _ _ _ _).preimage ((continuous_apply i).sub continuous_const)

omit [CompactSpace X] in
theorem self_family (h : Fixed ρ _ B) : B ∈ family D Γ ρ L F B :=
  ⟨h,fun _ _ _ => SModEq.rfl⟩

omit [CompactSpace X] in
theorem Preserves.trans (h : Preserves D Γ L F B₀ B₁) (h' : Preserves D Γ L F B₁ B₂) :
    Preserves D Γ L F B₀ B₂ := fun z hz i => (h' z hz i).trans (h z hz i)

omit [CompactSpace X] in
theorem Preserves.reflect (hs : SymGraph ρ Γ) (hd : RealDrift ρ D) (hF : SymSet ρ F)
    (hB : Fixed ρ _ B₀) (h : Preserves D Γ L F B₀ B) (hr : ρ) :
    Preserves D Γ L F B₀ (star B) := by
  intro z hz i
  have h₁ := star_slice hd hs hr (SModEq.sub_mem.mp (h _ (hF hr z hz) i))
  rw [starRingEnd_self_apply,star_sub (B i) (B₀ i),show star (B₀ i) = B₀ i from
    congrFun (hB hr) i] at h₁
  exact SModEq.sub_mem.mpr h₁

theorem preserves_convex (D : C(X,Square n)) (Γ L F) (B₀ : Tuple X n m) :
    Convex ℝ {B | Preserves D Γ L F B₀ B} := by
  intro A hA B hB a b ha hb he z hz i
  exact convex_mod _ _ (hA z hz i) (hB z hz i) ha hb he

theorem Preserves.average (hs : SymGraph ρ Γ) (hd : RealDrift ρ D) (hF : SymSet ρ F)
    (hB : Fixed ρ _ B₀) (h : Preserves D Γ L F B₀ B) :
    symmPart ρ B ∈ family D Γ ρ L F B₀ :=
  ⟨symmPart_fixed ρ _,symmPart_mem (preserves_convex D Γ L F B₀) h (h.reflect hs hd hF hB)⟩

end

instance : CompleteSpace (Fam D Γ ρ L F B₀) := by
  have := family_closed D Γ ρ L F B₀
  exact IsClosed.completeSpace_coe

theorem RankAt.preserve (hr : RankAt D Γ z B₀) (hL : 0 < L)
    (h : Preserves D Γ L F B₀ B) (hz : z ∈ F) : RankAt D Γ z B := by
  intro ℓ hl hi
  apply hr _ hl
  intro i
  have hh := hl _ (slice_mono hL (SModEq.sub_mem.mp (h z hz i)))
  rw [map_sub,hi,zero_sub,neg_eq_zero] at hh
  exact hh


theorem rel_symmPart (hd : RealDrift ρ D) (hs : SymGraph ρ Γ) (hz : SymSet ρ Z)
    (hu : SymOn ρ Z U) (h : ∀ z ∈ Z, appJ D z B (U z) ∈ slice D Γ z L)
    (z) (hZ : z ∈ Z) : appJ D z (symmPart ρ B) (U z) ∈ slice D Γ z L := by
  apply symmPart_mem (convex_solution D Γ z (U z)) (h z hZ)
  intro hr
  have hh := star_slice hd hs hr (h _ (hz hr z hZ))
  rw [star_appJ hd hr,starRingEnd_self_apply,hu hr z hZ,star_star] at hh
  exact hh

theorem Active.one_graph (h : Active D Γ ∅ Γ L M) (he : 0 < ε)
    (G : C(ℂ,Tuple X n m)) (hG : ∀ z, ‖G z‖ < ε) :
    ∃ A : Tuple X n m, ‖A‖ ≤ cost n M * ε ∧ ∀ z i, A i ≡ G z i [SMOD slice D Γ z L] := by
  let v (p : X × ℂ) := atX (G p.2) p.1
  have hv : Continuous v := atX_cont_both (G.continuous.comp continuous_snd) continuous_fst
  obtain ⟨A,hA,h⟩ := h.lift_tuple he hv (fun x z _ i =>
    ((G z i).norm_coe_le_norm x).trans_lt ((norm_le_pi_norm (G z) i).trans_lt (hG z)))
    (fun _ _ h => h.elim)
  exact ⟨A,hA,fun z i => SModEq.sub_mem.mpr fun x hx => SModEq.sub_mem.mp (h x z hx i)⟩

theorem Active.change (h : Active D Γ ∅ Γ L M) (he : 0 < ε) (hF : IsClosed F)
    (hz : IsClosed Z) (hFZ : Disjoint F Z)
    (G : C(ℂ,Tuple X n m)) (hG : ∀ z, dist (G z) B < ε) :
    ∃ A : Tuple X n m, dist A B ≤ cost n M * ε ∧ Preserves D Γ L F B A ∧
      ∀ z ∈ Z, ∀ i, A i ≡ G z i [SMOD slice D Γ z L] := by
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed hF hz hFZ
  let H : C(ℂ,Tuple X n m) := ⟨fun z => χ z • (G z - B),
    χ.continuous.smul (G.continuous.sub continuous_const)⟩
  have hH z : ‖H z‖ < ε := by
    change ‖χ z • (G z - B)‖ < _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ z).1,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (hχ z).2).trans_lt (hG z)
  obtain ⟨A,hA,hEq⟩ := h.one_graph he H hH
  refine ⟨A+B,by rwa [dist_eq_norm,add_sub_cancel_right],?_,?_⟩
  · intro z hz i
    have e : H z = 0 := by change χ z • (G z - B) = _; rw [show χ z = 0 from h0 hz,zero_smul ℝ (G z - B)]
    simpa only [Pi.add_apply,e,Pi.zero_apply,zero_add] using (hEq z i).add (SModEq.rfl (x := B i))
  · intro z hz i
    have e : H z = G z - B := by change χ z • (G z - B) = _; rw [show χ z = 1 from h1 hz,one_smul]
    simpa only [Pi.add_apply,e,Pi.sub_apply,sub_add_cancel] using (hEq z i).add (SModEq.rfl (x := B i))

theorem realize (h : Setting D Γ ρ L m) [NeZero L]
    (hM : Active D Γ ∅ Γ L M) (he : 0 < ε) (hF : IsClosed F) (hF' : SymSet ρ F)
    (hz : IsClosed Z) (hz' : SymSet ρ Z) (hFZ : Disjoint F Z)
    (hc : Continuous U) (hu : SymOn ρ Z U) (hB : Fixed ρ _ B)
    (hU : ∀ z ∈ Z, Choice D Γ B ε z (U z)) :
    ∃ A : Tuple X n m, A ∈ family D Γ ρ L F B ∧ dist A B ≤ Active.cost n M * ε ∧
      ∀ z ∈ Z, appJ D z A (U z) ∈ slice D Γ z L := by
  obtain ⟨G,hG,hg⟩ := solve_choices (p := id) h hz continuous_id hc he hU
  obtain ⟨A,hA,hP,hR⟩ := hM.change he hF hz hFZ G hG
  refine ⟨symmPart ρ A,hP.average h.sym h.drift hF' hB,(symmPart_dist hB A).trans hA,
    rel_symmPart h.drift h.sym hz' hu ?_⟩
  exact fun z hz => SModEq.zero.mp ((appJ_congr (hR z hz) (U z)).trans (SModEq.zero.mpr (hg z hz)))

end Primary
end Ensemble
