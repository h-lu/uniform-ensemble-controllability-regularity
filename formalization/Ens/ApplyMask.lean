module

public import Ens.Supported

/-! Joint lifts of a cutoff on one layer, preserving deeper layers. -/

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

variable {Ω Δ : Set (X × ℂ)} {P : Pol m}

variable {U W : Set (X × ℂ)} {χ : C(X × ℂ,ℝ)}

omit [CompactSpace X] in
theorem Mask.active (h : Mask ρ Ω Δ U Γ χ) (hc : IsCompact Ω) (hg : Ω ⊆ graph D)
    (hr : Regular D Γ Ω n M) :
    ∃ Λ, Active D Γ Λ Ω n M ∧ ∀ p ∈ Λ, χ p = 0 := by
  let Λ := Ω ∩ {p | χ p = 0}
  have he : Γ ∪ Λ = Ω := by
    refine Subset.antisymm (union_subset (h.sub.trans sdiff_subset) inter_subset_left)
      (fun p hp => ?_)
    by_cases h' : p ∈ Γ
    · exact Or.inl h'
    exact Or.inr ⟨hp,h.vanishes _ hp h'⟩
  exact ⟨Λ,⟨hg,he,h.compact,hc.inter_right (isClosed_eq χ.continuous continuous_const),
    hr,fun _ => enough_n _⟩,fun _ h => h.2⟩

omit [CompactSpace X] in
theorem Mask.norm_le (h : Mask ρ Ω Δ U Γ χ) (p) : ‖(χ p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.scale p).1]
  exact (h.scale p).2

def Matches (D : C(X,Square n)) (Ω : Set (X × ℂ)) (χ : C(X × ℂ,ℝ)) (B A : Tuple X n m) :=
  ∀ x z, (x,z) ∈ Ω → ∀ i, B i x ≡ (χ (x,z):ℂ) • A i x [SMOD lost (op (D x)) z n]

theorem Matches.form (h : Matches D Ω χ B₁ B₂) (P : Pol m) (hx : (x,z) ∈ Ω) :
    form D B₁ P x ≡ (χ (x,z):ℂ) • form D B₂ P x [SMOD lost (op (D x)) z n] := by
  rw [form_apply,form_apply,onPolys,onPolys,Finset.smul_sum]
  apply SModEq.sum
  intro i _
  rw [← map_smul]
  exact aeval_mod (h _ _ hx i) _

theorem Mask.lift (h : Mask ρ Ω Δ U Γ χ) (hM : Active D Γ Λ Ω n M)
    (hΛ : ∀ p ∈ Λ, χ p = 0) (hs : SymGraph ρ Ω) (hd : RealDrift ρ D)
    (hΔ : Δ ⊆ Ω) (hB : Fixed ρ _ B₀) (ha : Fixed ρ _ B₁)
    (hu : ∀ i, OnGraph D (graph D ∩ U) n (B₀ i))
    (he : 0 < ε) (hb : dist B₁ B₀ < ε) :
    ∃ B ∈ layerTuples D Δ ρ m, dist B B₀ ≤ Active.cost n M * ε ∧ Matches D Ω χ B B₁ := by
  let A := B₁ - B₀
  let v (p : X × ℂ) := (χ p : ℂ) • atX A p.1
  have hc : Continuous v :=
    (Complex.continuous_ofReal.comp χ.continuous).smul ((atX_cont A).comp continuous_fst)
  have hv (r : ρ) (x : X) (z : ℂ) (_ : (x,z) ∈ Ω) :
      v (x,conj z) = star (v (x,z)) := by
    have hA : star A = A := by unfold A; rw [star_sub,ha r,hB r]
    simp only [v,h.real r x z,star_smul,star_atX,hA]
    simp
  have hn x z (_ : (x,z) ∈ Γ) (i) : ‖v (x,z) i‖ < ε := by
    change ‖(χ (x,z) : ℂ) • A i x‖ < _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.norm_le _)).trans_lt
      (((A i).norm_coe_le_norm x).trans_lt ((norm_le_pi_norm A i).trans_lt
        (by rwa [dist_eq_norm] at hb)))
  obtain ⟨G,hG,hg,hg'⟩ := hM.fixed_lift hs hd he hc hv hn (fun x z hx i => by
    change (χ (x,z) : ℂ) • A i x ∈ _
    rw [hΛ _ hx,Complex.ofReal_zero,zero_smul]
    exact Submodule.zero_mem _)
  have ht : Matches D Ω χ (G+B₀) B₁ := by
    intro x z hx i
    have he := (hg' x z hx i).add (h.keeps (hu i) (hM.graph_sub hx))
    change G i x + B₀ i x ≡ (χ (x,z):ℂ) • (B₁ i x - B₀ i x) + _ [SMOD _] at he
    rw [← smul_add,sub_add_cancel] at he
    exact he
  refine ⟨G+B₀,⟨fun r => by rw [star_add,hG r,hB r],fun i x z hx => ?_⟩,
    by rwa [dist_eq_norm,add_sub_cancel_right],ht⟩
  have hm := ht x z (hΔ hx) i
  rwa [h.off_deep hΔ hx,Complex.ofReal_zero,zero_smul,SModEq.zero] at hm

theorem Mask.works (h : Mask ρ Ω Δ U Γ χ) (hM : Active D Γ Λ Ω n M)
    (hΛ : ∀ p ∈ Λ, χ p = 0) (hB : Matches D Ω χ B₀ B₁)
    (hf : OnGraph D (graph D ∩ U) n f) (hg : Generates D Γ n B₁)
    (he : 0 < ε) : ModWorks D Ω B₀ f ε := by
  let δ := ε / 2 / Active.cost n M
  have hd : 0 < δ := div_pos (half_pos he) hM.pos
  obtain ⟨P,hP⟩ := hg f δ hd
  let r := form D B₀ P - f
  have hr x z (hx : (x,z) ∈ Ω) :
      r x ≡ (χ (x,z):ℂ) • (form D B₁ P x - f x) [SMOD lost (op (D x)) z n] := by
    rw [smul_sub]
    exact (hB.form P hx).sub (h.keeps hf (hM.graph_sub hx))
  obtain ⟨g,hg,hg'⟩ := hM.lift (v := fun p => r p.1) (r.continuous.comp continuous_fst) hd
    (fun x z hx => ((hP x z hx).smul (h.norm_le (x,z))).of_mod (hr x z (h.sub hx).1))
    (fun x z hx => by
      have hm := hr x z (hM.union_eq ▸ Or.inr hx)
      rwa [hΛ _ hx,Complex.ofReal_zero,zero_smul,SModEq.zero] at hm)
  refine ⟨P,g,hg.trans_lt ?_,SModEq.sub_mem.mpr fun x z hx =>
    SModEq.sub_mem.mp (hg' x z hx).symm⟩
  rw [show δ = _ from rfl,mul_div_cancel₀ _ hM.pos.ne']
  exact half_lt_self he

end Primary
end Ensemble

