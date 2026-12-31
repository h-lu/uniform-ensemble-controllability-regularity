module

public import Ens.Statement

/-! Common finite refinements of controls and integration of continuous pieces. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

namespace Step

variable {T : ℝ} {u v : ℝ → Vec K m}

theorem pos (h : Step T u) : 0 < T := by
  obtain ⟨N, hN, τ, hτ, rfl₀, rflT, _⟩ := h
  rw [← rfl₀, ← rflT]
  exact hτ (Fin.lt_def.mpr hN)

private def Cuts (T : ℝ) (u : ℝ → Vec K m) (s : Finset ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → b < T → (∀ c ∈ s, c < a ∨ b < c) → u a = u b

private theorem cuts (h : Step T u) : ∃ s, Cuts T u s := by
  obtain ⟨N, _, τ, _, h0, hT, hc⟩ := h
  refine ⟨Finset.univ.image τ, fun a b ha hab hb hs => ?_⟩
  let r := Finset.univ.filter fun i => τ i < a
  have hr : r.Nonempty := ⟨0, by simpa [r, h0]⟩
  let i := r.max' hr
  have hi : τ i < a := (Finset.mem_filter.mp (r.max'_mem hr)).2
  have hil : i ≠ Fin.last N := by
    intro he
    rw [he, hT] at hi
    exact (hab.trans_lt (hb.trans hi)).false
  let j := i.castPred hil
  have hj : j.castSucc = i := Fin.castSucc_castPred i hil
  have ha' : τ j.castSucc < a := hj.symm ▸ hi
  have hb' : b < τ j.succ := by
    refine (hs _ (Finset.mem_image_of_mem τ (Finset.mem_univ j.succ))).resolve_left ?_
    intro hl
    have hm : j.succ ≤ i := r.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    exact (not_le_of_gt Fin.castSucc_lt_succ) (hm.trans hj.ge)
  obtain ⟨c, hjc⟩ := hc j
  exact (hjc a ⟨ha', hab.trans_lt hb'⟩).trans (hjc b ⟨ha'.trans_le hab, hb'⟩).symm

private theorem of_cuts (hT : 0 < T) (s : Finset ℝ) (hc : Cuts T u s) : Step T u := by
  let p := insert 0 (insert T (s.filter (· ∈ Icc 0 T)))
  have hp : ∀ t ∈ p, t ∈ Icc 0 T := by
    intro t ht
    simp only [p, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl|rfl|h
    · exact ⟨le_rfl, hT.le⟩
    · exact ⟨hT.le, le_rfl⟩
    · exact h.2
  have hp0 : 0 ∈ p := by simp [p]
  have hpT : T ∈ p := by simp [p]
  obtain ⟨N, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨0,hp0⟩).ne'
  let τ : Fin (N+1) ↪o ℝ := p.orderEmbOfFin hn
  have hm (i) := hp _ (p.orderEmbOfFin_mem hn i)
  have hr : Set.range τ = (p : Set ℝ) := p.range_orderEmbOfFin hn
  have h0 : τ 0 = 0 := by
    obtain ⟨j,hj⟩ := hr.symm.subset hp0
    exact le_antisymm ((τ.monotone (Fin.zero_le j)).trans hj.le) (hm _).1
  have ht : τ (Fin.last N) = T := by
    obtain ⟨j,hj⟩ := hr.symm.subset hpT
    exact le_antisymm (hm _).2 (hj.ge.trans (τ.monotone (Fin.le_last _)))
  have hN : 0 < N := by
    have hh : (0 : Fin (N+1)) < Fin.last N := τ.lt_iff_lt.mp (by rwa [h0, ht])
    exact Fin.lt_def.mp hh
  refine ⟨N, hN, τ, τ.strictMono, h0, ht, fun i => ?_⟩
  have he : ∀ a ∈ Ioo (τ i.castSucc) (τ i.succ), ∀ b ∈ Ioo (τ i.castSucc) (τ i.succ), a ≤ b → u a = u b := by
    intro a ha b hb hab
    have ha' := (hm i.castSucc).1.trans_lt ha.1
    have hb' := hb.2.trans_le (hm i.succ).2
    apply hc a b ha' hab hb'
    intro c hc'
    by_contra! h
    have hcp : c ∈ p := by
      have hc0 := ha'.trans_le h.1
      have hcT := h.2.trans_lt hb'
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hc', hc0.le, hcT.le⟩))
    obtain ⟨j,rfl⟩ := hr.symm.subset hcp
    have hj := Fin.castSucc_lt_iff_succ_le.mp (τ.lt_iff_lt.mp (ha.1.trans_le h.1))
    exact (τ.monotone hj).not_gt (h.2.trans_lt hb.2)
  obtain ⟨a, ha⟩ := exists_between (τ.strictMono (Fin.castSucc_lt_succ (i := i)))
  refine ⟨u a, fun b hb => ?_⟩
  rcases le_total b a with h|h
  · exact he b hb a ha h
  · exact (he a ha b hb h).symm

theorem add (hu : Step T u) (hv : Step T v) : Step T (u + v) := by
  obtain ⟨s, hs⟩ := cuts hu
  obtain ⟨r, hr⟩ := cuts hv
  refine of_cuts hu.pos (s ∪ r) fun a b ha hab hb h => ?_
  exact congrArg₂ (· + ·) (hs a b ha hab hb fun c hc => h c (Finset.mem_union_left _ hc))
    (hr a b ha hab hb fun c hc => h c (Finset.mem_union_right _ hc))

theorem map {K' : Type} [RCLike K'] (hu : Step T u) (f : Vec K m → Vec K' n) :
    Step T (f ∘ u) := by
  obtain ⟨N,hN,τ,hτ,h0,hT,h⟩ := hu
  refine ⟨N,hN,τ,hτ,h0,hT,fun i => ?_⟩
  obtain ⟨c,hc⟩ := h i
  exact ⟨f c, fun t ht => congrArg f (hc t ht)⟩

theorem const (hT : 0 < T) (c : Vec K m) : Step T (fun _ => c) :=
  of_cuts hT ∅ fun _ _ _ _ _ _ => rfl

theorem pulse (hT : 0 < T) (b : ℝ) (c : Vec K m) :
    Step T ((Iic b).indicator fun _ => c) := by
  refine of_cuts hT {b} fun a a' _ ha _ h => ?_
  rcases h b (Finset.mem_singleton_self b) with hl|hr
  · simp [Set.indicator, hl.not_ge, (hl.trans_le ha).not_ge]
  · simp [Set.indicator, hr.le, ha.trans hr.le]

theorem integrable {E : Type*} [NormedAddCommGroup E] (hu : Step T u)
    {f : ℝ → Vec K m → E} (hf : ∀ c, Continuous fun t => f t c) :
    IntervalIntegrable (fun t => f t (u t)) volume 0 T := by
  obtain ⟨N,_,τ,hτ,h0,hT,h⟩ := hu
  let a : ℕ → ℝ := fun i => if hi : i < N+1 then τ ⟨i,hi⟩ else T
  have ha0 : a 0 = 0 := by simpa [a] using h0
  have haT : a N = T := by simpa [a, Fin.last] using hT
  rw [← ha0, ← haT]
  apply IntervalIntegrable.trans_iterate
  intro k hk
  let i : Fin N := ⟨k,hk⟩
  have h1 : a k = τ i.castSucc := dite_eq_left (Nat.lt_succ_of_lt hk)
  have h2 : a (k+1) = τ i.succ := dite_eq_left (Nat.succ_lt_succ hk)
  rw [h1, h2]
  obtain ⟨c,hc⟩ := h i
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hτ Fin.castSucc_lt_succ).le]
  refine ((hf c).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  exact fun t ht => congrArg (f t) (hc t ht).symm

end Step
end Ensemble

