module

public import Ens.SolveMod

/-! Full-rank extension of corrected columns and of their leading relation. -/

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

open Ensemble.Selection

variable {Y : Type*} [MetricSpace Y] {S H W : Set Y} {d : ℕ}
  {R : ColumnsBasis D Γ ρ z k} {J : Ground K ρ}

variable [CompactSpace Y] [ContractibleSpace Y] [NeZero L] {U₀ : Y → Col L m}
  {e : ℕ}

omit [ContractibleSpace Y] in
theorem extend_rank (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)
    (hc : IsClosed S) (hp : Patches e S) (hR : Room K k (m-1) e)
    (ht : Fits Y d) (hR' : Room K k m d)
    (hu : Continuous U₀) (hs : ∀ t ∈ S, Fixed ρ _ (U₀ t))
    (he : 0 < ε) (hB : Fixed ρ _ B) (hU : ∀ t ∈ S, Choice D Γ B ε z (U₀ t)) :
    ∃ A : C(Y,Tuple X n m), (∀ t, Fixed ρ _ (A t) ∧ dist (A t) B < ε ∧
      R.matrix J (A t) ∈ full K k m) ∧
      ∀ t ∈ S, appJ D z (A t) (U₀ t) ∈ slice D Γ z L := by
  obtain ⟨C,hC,hC'⟩ := edge_rank h hz R J hc hp hR hu hs he hB hU
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range C.continuous).exists_thickening_subset_open
    isOpen_ball (range_subset_iff.mpr (fun t => mem_ball.mpr (hC t).2))
  obtain ⟨G,hG,hG'⟩ := R.perturb J hR' ht hc C.continuous (fun t => (hC t).1)
    (fun t ht => (hC' _ ht).2) hδ
  refine ⟨C+G,fun t => ⟨fun hr => ?_,?_,(hG' t).2.2⟩,fun t ht => ?_⟩
  · rw [ContinuousMap.add_apply,star_add,(hC t).1 hr,(hG' t).1 hr]
  · exact mem_ball.mp (hsub (mem_thickening_iff.mpr
      ⟨C t,mem_range_self t,by simpa [dist_eq_norm] using (hG' t).2.1⟩))
  rw [ContinuousMap.add_apply,hG _ ht,add_zero]
  exact (hC' _ ht).1

theorem choose_lead (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)
    (hx : Side S H) (hp : Patches e S) (hR : Room K k (m-1) e)
    (ht : Fits Y d) (hR' : Room K k m d) (hd : d ≤ finrank ℝ K) (hk : k < m)
    (hu : Continuous U₀) (hs : ∀ t ∈ S, Fixed ρ _ (U₀ t))
    (he : 0 < ε) (hB : Fixed ρ _ B) (hU : ∀ t ∈ S, Choice D Γ B ε z (U₀ t)) :
    ∃ (A : C(Y,Tuple X n m)) (a : C(Y,Scalars m)) (c : Y → ℂ),
      ContinuousOn c S ∧ (∀ t ∈ H, c t = 1) ∧
      (∀ t ∈ S, c t ≠ 0 ∧ Fixed ρ _ (c t) ∧ a t = c t • lead (U₀ t) ∧
        appJ D z (A t) (U₀ t) ∈ slice D Γ z L) ∧
      ∀ t, Fixed ρ _ (A t) ∧ dist (A t) B < ε ∧ RankAt D Γ z (A t) ∧
        Fixed ρ _ (a t) ∧ a t ≠ 0 ∧ mix (A t) (a t) ∈ slice D Γ z 1 := by
  obtain ⟨A,hA,hA'⟩ := extend_rank h hz R J hx.closed hp hR ht hR' hu hs he hB hU
  let f : C(Y,ListVec K m) := ⟨fun t => J.down (lead (U₀ t)),J.down_cont.comp
    (lead.continuous_of_finiteDimensional.comp hu)⟩
  have hf t (ht : t ∈ S) : J.up (f t) = lead (U₀ t) :=
    J.up_down (fun hr => by rw [← lead_star,hs t ht hr])
  have hh (t) (ht : t ∈ S) : f t ≠ 0 ∧ mult (R.matrix J (A t)) (f t) = 0 := by
    refine ⟨J.up_ne.mp (by rw [hf _ ht]; exact (hU t ht).1),
      (R.mix_zero J (hA t).1 (f t)).mpr ?_⟩
    rw [hf _ ht]
    exact SModEq.zero.mp ((appJ_lead D Γ z (A t) (U₀ t)).symm.trans
      (SModEq.zero.mpr (slice_mono h.positive (hA' _ ht))))
  obtain ⟨g,c,hc,hc',hg,hg'⟩ := hx.matrix ht hd hk ((R.matrix_cont J).comp A.continuous)
    (fun t => (hA t).2.2) f hh
  refine ⟨A,⟨_,J.up_cont.comp g.continuous⟩,J.ofK ∘ c,J.cont.comp_continuousOn hc,
    fun t h => by simp [hc' t h],fun t h => ⟨map_ne_zero_iff J.ofK J.ofK.injective |>.mpr
      (hg _ h).1,J.fixed _,?_,hA' _ h⟩,fun t =>
      ⟨(hA t).1,(hA t).2.1,R.rank J (hA t).1 (hA t).2.2,J.up_fixed _,J.up_ne.mpr (hg' t).1,
        (R.mix_zero J (hA t).1 _).mp (hg' t).2⟩⟩
  change J.up (g t) = _
  rw [(hg _ h).2,J.up_smul,hf _ h]
  rfl

end Primary
end Ensemble

