module

public import Ens.RootGraph

/-! Closed multiplicity graphs and separation away from the doubled level. -/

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

def hits (f : Enum n) (z : ℂ) := Finset.univ.filter fun i => z = f i

theorem mem_hits {f : Enum n} {i} : i ∈ hits f z ↔ z = f i := by simp [hits]

theorem order_count {f : Enum n} (h : (x,f) ∈ catalog D) (z) :
    (op (D x)).charpoly.rootMultiplicity z = (hits f z).card := by
  rw [← count_roots,← show bag f = (op (D x)).charpoly.roots from h,bag,Multiset.count_map]
  rfl

theorem order_le (D : C(X,Square n)) (x : X) (z : ℂ) :
    (op (D x)).charpoly.rootMultiplicity z ≤ n := by
  obtain ⟨f,hf⟩ := has_enum D x
  rw [order_count hf]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

def levelGraph (D : C(X,Square n)) (k : ℕ) :=
  {p ∈ graph D | k ≤ (op (D p.1)).charpoly.rootMultiplicity p.2}

theorem level_mono (D : C(X,Square n)) (h : j ≤ k) : levelGraph D k ⊆ levelGraph D j :=
  fun _ hp => ⟨hp.1,h.trans hp.2⟩

@[simp] theorem level_one (D : C(X,Square n)) : levelGraph D 1 = graph D := by
  refine Subset.antisymm (fun _ h => h.1) ?_
  rintro ⟨x,z⟩ hz
  refine ⟨hz,?_⟩
  exact (rootMultiplicity_pos (op (D x)).charpoly_monic.ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (End.hasEigenvalue_iff_mem_spectrum.mpr hz))

theorem exists_closed {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    {K : Set W} (hk : IsCompact K) {P : W → Y → Prop}
    (hp : IsClosed {q : W × Y | P q.1 q.2}) : IsClosed {y | ∃ x ∈ K, P x y} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let u : K × Y → W × Y := fun q => (q.1.val,q.2)
  have hu : Continuous u := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  convert isClosedMap_snd_of_compactSpace _ (hp.preimage hu) using 1
  ext y
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨(⟨x,hx⟩,y),h,rfl⟩
  · rintro ⟨⟨⟨x,hx⟩,y⟩,h,rfl⟩
    exact ⟨x,hx,h⟩

theorem hits_closed {W : Type*} [TopologicalSpace W] {f : W → Enum n}
    (hf : Continuous f) {z : W → ℂ} (hz : Continuous z) (s : Finset (Fin n)) :
    IsClosed {w : W | s ⊆ hits (f w) (z w)} := by
  simp only [Finset.subset_iff,mem_hits,ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq hz ((continuous_apply i).comp hf)

variable [CompactSpace X]

theorem order_closed (D : C(X,Square n)) (k) :
    IsClosed {p : X × ℂ | k ≤ (op (D p.1)).charpoly.rootMultiplicity p.2} := by
  let P (q : X × Enum n) (p : X × ℂ) :=
    q.1 = p.1 ∧ ∃ s : Finset (Fin n), k ≤ s.card ∧ s ⊆ hits q.2 p.2
  have h : IsClosed {q : (X × Enum n) × (X × ℂ) | P q.1 q.2} := by
    unfold P
    simp only [ofPred_and,ofPred_exists]
    exact (isClosed_eq continuous_fst.fst continuous_snd.fst).inter
      (isClosed_iUnion_of_finite fun s => isClosed_const.inter
        (hits_closed continuous_fst.snd continuous_snd.snd s))
  convert exists_closed (catalog_compact D) h using 1
  ext ⟨x,z⟩
  constructor
  · intro hh
    obtain ⟨f,hf⟩ := has_enum D x
    exact ⟨_,hf,rfl,hits f z,(order_count hf z) ▸
      (show k ≤ (op (D x)).charpoly.rootMultiplicity z from hh),Finset.Subset.refl _⟩
  · rintro ⟨⟨x',f⟩,hf,he,s,hs,hs'⟩
    change x' = x at he
    subst x'
    exact hs.trans ((Finset.card_le_card hs').trans_eq (order_count hf z).symm)


theorem level_compact (D : C(X,Square n)) (k) : IsCompact (levelGraph D k) :=
  (graph_compact D).inter_right (order_closed _ _)

def Twin (D : C(X,Square n)) (k : ℕ) (p : X × ℂ) (w : ℂ) :=
  ∃ q ∈ catalog D, q.1 = p.1 ∧ ∃ s t : Finset (Fin n),
    (k ≤ s.card ∧ k ≤ t.card ∧ Disjoint s t) ∧ s ⊆ hits q.2 p.2 ∧ t ⊆ hits q.2 w

theorem twin_closed (D : C(X,Square n)) (k) :
    IsClosed {p : (X × ℂ) × ℂ | Twin D k p.1 p.2} := by
  unfold Twin
  apply exists_closed (catalog_compact D)
  simp only [ofPred_and,ofPred_exists]
  exact (isClosed_eq continuous_fst.fst continuous_snd.fst.fst).inter
    (isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun t =>
      (isClosed_const.inter (isClosed_const.inter isClosed_const)).inter
        ((hits_closed continuous_fst.snd continuous_snd.fst.snd s).inter
          (hits_closed continuous_fst.snd continuous_snd.snd t)))

omit [CompactSpace X] in
theorem twin_pair (hz : (x,z) ∈ levelGraph D k) (hw : (x,w) ∈ levelGraph D k) (h : z ≠ w) :
    Twin D k (x,z) w := by
  obtain ⟨f,hf⟩ := has_enum D x
  refine ⟨_,hf,rfl,hits f z,hits f w,⟨hz.2.trans_eq (order_count hf _),
    hw.2.trans_eq (order_count hf _),Finset.disjoint_left.mpr ?_⟩,
      Finset.Subset.refl _,Finset.Subset.refl _⟩
  exact fun _ h1 h2 => h ((mem_hits.mp h1).trans (mem_hits.mp h2).symm)

omit [CompactSpace X] in
theorem twin_same (hz : (x,z) ∈ graph D) (h : Twin D k (x,z) z) :
    (x,z) ∈ levelGraph D (2*k) := by
  obtain ⟨⟨x',f⟩,hf,he,s,t,⟨hs,ht,hst⟩,hs',ht'⟩ := h
  change x' = x at he
  subst x'
  refine ⟨hz,?_⟩
  change 2*k ≤ (op (D x)).charpoly.rootMultiplicity z
  rw [two_mul,order_count hf]
  exact (add_le_add hs ht).trans ((Finset.card_union_of_disjoint hst).symm.trans_le
    (Finset.card_le_card (Finset.union_subset hs' ht')))

theorem separated (hk : IsCompact Γ) (hΓ : Γ ⊆ levelGraph D k \ levelGraph D (2*k)) :
    ∃ δ > 0, ∀ x z w, (x,z) ∈ Γ → (x,w) ∈ levelGraph D k → z ≠ w → δ ≤ dist z w := by
  let S := (Γ ×ˢ (Prod.snd '' levelGraph D k)) ∩ {p : (X × ℂ) × ℂ | Twin D k p.1 p.2}
  have hc : IsCompact S :=
    (hk.prod ((level_compact D k).image continuous_snd)).inter_right (twin_closed D k)
  let f : (X × ℂ) × ℂ → ℝ := fun p => dist p.1.2 p.2
  have hf : Continuous f := continuous_fst.snd.dist continuous_snd
  have hn : 0 ∉ f '' S := by
    rintro ⟨⟨⟨x,z⟩,w⟩,⟨⟨hz,_⟩,hh⟩,he⟩
    have e : z = w := dist_eq_zero.mp he
    subst w
    exact (hΓ hz).2 (twin_same (hΓ hz).1.1 hh)
  obtain ⟨δ,hd,h⟩ := Metric.isOpen_iff.mp (hc.image hf).isClosed.isOpen_compl _ hn
  refine ⟨δ,hd,fun x z w hz hw he => le_of_not_gt fun ht => ?_⟩
  have hm : ((x,z),w) ∈ S :=
    ⟨⟨hz,mem_image_of_mem _ hw⟩,twin_pair (hΓ hz).1 hw he⟩
  exact h (show f ((x,z),w) ∈ ball 0 δ by simpa [f] using ht)
    (mem_image_of_mem _ hm)

end Primary
end Ensemble

