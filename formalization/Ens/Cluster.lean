module

public import Ens.SelectRoot
public import Ens.Uniform

/-! Extending a vector in a joint range to a section vanishing along nearby clusters. -/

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

theorem Enough.stable (h : Enough T L) (z : ℂ) (k : ℕ) : lost T z L ≤ lost T z k := by
  rintro _ ⟨a,rfl⟩
  refine Submodule.iSup_induction (fun w => LinearMap.ker (shift T w ^ L))
    (motive := fun a => (shift T z ^ L) a ∈ lost T z k) (x := a)
    (by rw [show _ = ⊤ from h]; trivial) ?_ (by simp)
    (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  intro w b hb
  by_cases he : w = z
  · subst w
    rw [LinearMap.mem_ker.mp hb]
    exact Submodule.zero_mem _
  rw [← SModEq.zero]
  rw [shift_eval,← map_pow]
  simpa only [map_zero] using aeval_mod (SModEq.zero.mpr
    (primary_lost he (ker_sub_primary T w L hb) k)) ((Polynomial.X - C z)^L)

def cutFactor (χ : C(ℂ,ℝ)) (L : ℕ) (w : ℂ) :=
  1 - C (χ w : ℂ) + C (χ w : ℂ) * (Polynomial.X - C w)^L

def cutPoly (D : C(X,Square n)) (χ : C(ℂ,ℝ)) (L : ℕ) (x : X) :=
  ((roots D x).map (cutFactor χ L)).prod

theorem cut_enum {f : Enum n} (h : (x,f) ∈ catalog D) (χ L) :
    cutPoly D χ L x = ∏ i, cutFactor χ L (f i) := by
  rw [cutPoly,← show bag f = _ from h,bag,Multiset.map_map]; rfl

theorem cut_range (h : Enough (op (D x)) L) {s : Finset ℂ} {χ : C(ℂ,ℝ)}
    (ha : ∀ z ∈ s, a ∈ lost (op (D x)) z L) (h₁ : ∀ z ∈ s, χ z = 1)
    (h₀ : ∀ z, (x,z) ∈ graph D → z ∉ s → χ z = 0) :
    ∃ b, aeval (op (D x)) (cutPoly D χ L x) b = a := by
  have hd : cutPoly D χ L x ∣ factors s (L*n) := by
    obtain ⟨f,hf⟩ := has_enum D x
    have e : factors s (L*n) = ∏ _ : Fin n, factors s L := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,factors,pow_mul,Finset.prod_pow]
    rw [cut_enum hf,e]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
    by_cases hz : f i ∈ s
    · simpa [cutFactor,h₁ _ hz] using factor_dvd hz L
    · simp [cutFactor,h₀ _ (enum_roots hf i) hz]
  obtain ⟨b,hb⟩ := in_joint_range (s := s) (fun z hz => h.stable z (L*n) (ha z hz))
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,map_mul,mul_apply_eq_comp] at hb
  exact ⟨_,hb⟩

theorem cut_lost {χ : C(ℂ,ℝ)} (h : (x,z) ∈ graph D) (hχ : χ z = 1) (L) (a) :
    aeval (op (D x)) (cutPoly D χ L x) a ∈ lost (op (D x)) z L := by
  apply lost_of_dvd
  apply Multiset.dvd_prod
  exact Multiset.mem_map.mpr ⟨z,graph_iff.mp h,by simp [cutFactor,hχ]⟩


theorem cut_prod_cont {Y : Type*} [TopologicalSpace Y] {F : Y → Square n} {f : Y → Enum n}
    (hF : Continuous F) (hf : Continuous f) (χ : C(ℂ,ℝ)) (L : ℕ) (a : V n)
    (s : Finset (Fin n)) :
    Continuous fun y => aeval (op (F y)) (∏ i ∈ s, cutFactor χ L (f y i)) a := by
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert i s hi ih =>
    have h := (continuous_apply i).comp hf
    have hc := Complex.continuous_ofReal.comp (χ.continuous.comp h)
    simp only [Finset.prod_insert hi,cutFactor,map_mul,map_add,map_sub,map_one,
      map_pow,aeval_C,aeval_X,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.sub_apply,
      one_apply_eq_self,algebraMap_end_apply]
    exact (ih.sub (hc.smul ih)).add (hc.smul (power_cont hF h ih L))

variable [CompactSpace X]

theorem cut_cont (D : C(X,Square n)) (χ : C(ℂ,ℝ)) (L : ℕ) (a : V n) :
    Continuous fun y => aeval (op (D y)) (cutPoly D χ L y) a := by
  let : CompactSpace (catalog D) := isCompact_iff_compactSpace.mp (catalog_compact D)
  let π : catalog D → X := fun q => q.val.1
  have hc : Continuous π := continuous_subtype_val.fst
  have hπ : IsQuotientMap π := hc.isClosedMap.isQuotientMap hc fun x => by
    obtain ⟨f,hf⟩ := has_enum D x
    exact ⟨⟨_,hf⟩,rfl⟩
  apply hπ.continuous_iff.mpr
  convert cut_prod_cont (D.continuous.comp hc) continuous_subtype_val.snd χ L a Finset.univ using 1
  funext p
  simp only [Function.comp_apply,π,cut_enum (x := p.val.1) (f := p.val.2) p.property]

theorem extend_joint (hg : Γ ⊆ graph D) (h : Enough (op (D x)) L)
    (ha : ∀ z, (x,z) ∈ Γ → a ∈ lost (op (D x)) z L) :
    ∃ f : C(X,V n), f x = a ∧ ∃ U : Set ℂ, IsOpen U ∧
      (∀ z, (x,z) ∈ Γ → z ∈ U) ∧
      ∀ y z, (y,z) ∈ graph D → z ∈ U → f y ∈ lost (op (D y)) z L := by
  let S := {z | (x,z) ∈ Γ}
  let K := {z | (x,z) ∈ graph D} \ S
  have hs : S.Finite := (graph_fin D x).subset fun _ h => hg h
  have hk : K.Finite := (graph_fin D x).subset sdiff_subset
  obtain ⟨U,hu,hU,he⟩ := normal_exists_closure_subset hs.isClosed hk.isClosed.isOpen_compl
    (fun z hz h => h.2 hz)
  obtain ⟨χ,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hk.isClosed isClosed_closure
    (disjoint_left.mpr fun z hz hh => he hh hz)
  obtain ⟨b,hb⟩ := cut_range (χ := χ) h (s := hs.toFinset)
    (fun z hz => ha z (hs.mem_toFinset.mp hz))
    (fun z hz => h₁ (subset_closure (hU (hs.mem_toFinset.mp hz))))
    (fun z hz hn => h₀ ⟨hz,fun ht => hn (hs.mem_toFinset.mpr ht)⟩)
  exact ⟨⟨_,cut_cont D χ L b⟩,hb,U,hu,fun _ hz => hU hz,
    fun _ _ h hz => cut_lost h (show χ _ = 1 from h₁ (subset_closure hz)) _ _⟩

end Primary
end Ensemble
