module

public import Ens.ReadMatrix
public import Ens.Patches

/-! Spreading a small exact perturbation from a single coefficient chart. -/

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

section

omit [CompactSpace X] in
theorem appJ_nocol (D : C(X,Square n)) (z) (u : Col L m) :
    appJ D z (0 : Tuple X n m) u = 0 := by
  simpa using appJ_diff D z (0 : Tuple X n m) 0 u

theorem symm_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Star E] [ContinuousStar E]
    (ρ) : Continuous (symmPart (E := E) ρ) := by
  change Continuous fun a : E => symmPart ρ a
  by_cases h : ρ
  · simp only [symmPart,h,↓reduceIte]
    fun_prop
  simp only [symmPart,h,↓reduceIte]
  exact continuous_id

theorem symm_fix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Star E] {a : E}
    (h : Fixed ρ _ a) : symmPart ρ a = a := by
  unfold symmPart
  split
  · rw [h ‹_›,← add_smul,add_halves,one_smul]
  exact rfl

omit [CompactSpace X] in
theorem symm_tuple_apply (ρ) (B : Tuple X n m) (j) :
    symmPart ρ B j = symmPart ρ (B j) := by unfold symmPart; split <;> rfl

theorem symm_relation (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z) (hu : Fixed ρ _ u)
    (hA : appJ D z B u ∈ slice D Γ z L) :
    appJ D z (symmPart ρ B) u ∈ slice D Γ z L := by
  apply symmPart_mem (convex_solution D Γ z u) hA
  intro r
  have hh := star_slice h.drift h.sym r hA
  rwa [star_appJ h.drift r,show conj z = z from hz r,hu r] at hh

end

theorem spread_on [ParacompactSpace Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Y → Set E} (hv : ∀ y, Convex ℝ (F y)) (h0 : ∀ y, (0:E) ∈ F y)
    (hw : IsClosed W) {f : Y → E}
    (hl : ∀ y ∈ W, ∃ U ∈ 𝓝 y, ContinuousOn f U ∧ ∀ t ∈ U, f t ∈ F t) :
    ∃ g : C(Y,E), (∀ t, g t ∈ F t) ∧ EqOn g f W := by
  let G t := F t ∩ {a | t ∈ W → a = f t}
  have hc t : Convex ℝ (G t) := by
    by_cases ht : t ∈ W
    · have e : G t = F t ∩ {f t} := by ext; simp [G,ht]
      rw [e]
      exact (hv t).inter (convex_singleton _)
    · simpa [G,ht] using hv t
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local hc (fun y => by
    by_cases hy : y ∈ W
    · obtain ⟨U,hu,hf,hf'⟩ := hl y hy
      exact ⟨U,hu,f,hf,fun t ht => ⟨hf' t ht,fun _ => rfl⟩⟩
    exact ⟨Wᶜ,hw.isOpen_compl.mem_nhds hy,fun _ => 0,continuousOn_const,
      fun t ht => ⟨h0 t,fun h => (ht h).elim⟩⟩)
  exact ⟨g,fun t => (hg t).1,fun t ht => (hg t).2 ht⟩

variable [NeZero L] {v₀ : Y → Col L m}

theorem repair_bound (D : C(X,Square n)) (z : ℂ) (he : 0 < ε) (hw : IsCompact W)
    (hv : Continuous v₀) (hi : ∀ t ∈ W, lead (v₀ t) i ≠ 0) :
    ∃ δ > 0, ∀ B : Tuple X n m, ‖B‖ < δ → ∀ t ∈ W, ‖repair D z i B (v₀ t) 0‖ < ε := by
  let U := {p : Tuple X n m × Y | lead (v₀ p.2) i ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun ((continuous_apply _).comp
    (lead.continuous_of_finiteDimensional.comp (hv.comp continuous_snd))) continuous_const
  have hh : ∀ᶠ B in 𝓝 (0 : Tuple X n m), ∀ t ∈ W, ‖repair D z i B (v₀ t) 0‖ < ε := by
    apply compact_zero hw he
    intro t ht
    have hc := repair_cont (s := U) (i := i) D (continuousOn_const (c := z))
      continuous_fst.continuousOn (hv.comp continuous_snd).continuousOn
      (continuousOn_const (c := 0)) (fun _ h => h)
    have hm := hc.continuousAt (ho.mem_nhds (x := (0,t)) (hi t ht))
    have hz : repair D z i (0 : Tuple X n m) (v₀ t) 0 = 0 := by simp [repair,appJ_nocol]
    have hh := hm.tendsto
    rw [nhds_prod_eq] at hh
    simpa only [Function.comp_apply,hz] using hh.mono_left (prod_mono le_rfl (nhdsWithin_le_nhds (s := W)))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hh
  exact ⟨δ,hδ,fun B hb => h (mem_ball_zero_iff.mpr hb)⟩



theorem spread_changes [ParacompactSpace Y] (D : C(X,Square n)) (Γ) (z : ℂ)
    (he : 0 < ε) (hw : IsCompact W) (hv : Continuous v₀)
    (hi : ∀ t ∈ W, lead (v₀ t) i ≠ 0) :
    ∃ δ > 0, ∀ b : C(Y,Tuple X n m), (∀ t ∈ W, ‖b t‖ < δ) →
      ∃ g : C(Y,Tuple X n m), (∀ t, ‖g t‖ < ε ∧ appJ D z (g t) (v₀ t) ∈ slice D Γ z L) ∧
        ∀ t ∈ W, ∀ j, j ≠ i → g t j = b t j := by
  obtain ⟨δ,hδ,hb⟩ := repair_bound D z he hw hv hi
  refine ⟨δ,hδ,fun b hb' => ?_⟩
  let F t := ball (0 : Tuple X n m) ε ∩ {a | appJ D z a (v₀ t) ∈ slice D Γ z L}
  let f t := repair D z i (b t) (v₀ t) 0
  let U := {t | lead (v₀ t) i ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun ((continuous_apply _).comp
    (lead.continuous_of_finiteDimensional.comp hv)) continuous_const
  have hc : ContinuousOn f U := repair_cont D continuousOn_const b.continuous.continuousOn
    hv.continuousOn continuousOn_const (fun _ h => h)
  have hl t (ht : t ∈ W) : ∃ V ∈ 𝓝 t, ContinuousOn f V ∧ ∀ y ∈ V, f y ∈ F y := by
    have hu := ho.mem_nhds (hi t ht)
    have hf : f t ∈ ball 0 ε := mem_ball_zero_iff.mpr (hb _ (hb' t ht) t ht)
    exact ⟨U ∩ f ⁻¹' ball 0 ε,inter_mem hu ((hc.continuousAt hu).preimage_mem_nhds
      (isOpen_ball.mem_nhds hf)),hc.mono inter_subset_left,fun y hy =>
      ⟨hy.2,repaired (hi := hy.1) (Submodule.zero_mem _) _⟩⟩
  obtain ⟨g,hg,hg'⟩ := spread_on (F := F)
    (fun _ => (convex_ball _ _).inter (convex_solution _ _ _ _))
    (fun _ => ⟨mem_ball_self he,by simp [appJ_nocol]⟩) hw.isClosed hl
  exact ⟨g,fun t => ⟨mem_ball_zero_iff.mp (hg t).1,(hg t).2⟩,fun t ht j hj => by
    rw [hg' ht]; simp [f,repair,Pi.single_eq_of_ne hj]⟩

end Primary
end Ensemble

