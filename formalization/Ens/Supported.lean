module

public import Ens.LayerCut

/-! Approximate simultaneous support away from a closed lower layer. -/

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
theorem OnGraph.mono (hf : OnGraph D Γ L f) (hs : Λ ⊆ Γ) : OnGraph D Λ L f :=
  fun x z hx => hf x z (hs hx)

theorem Vanish.average (h : Vanish D Δ n f)
    (hd : RealDrift ρ D) (hs : SymGraph ρ Δ) : Vanish D Δ n (symmPart ρ f) := by
  obtain ⟨U,hu,hU,h⟩ := h
  refine ⟨symOpen ρ U,symOpen_open ρ hu,hs.symOpen_sub hU,?_⟩
  let S := graph D ∩ symOpen ρ U
  have h₁ : f ∈ blind D S := h.mono (fun _ h => ⟨h.1,h.2.1⟩)
  have h₂ : ρ → star f ∈ blind D S := by
    intro hr x z hx
    have hh := star_lost (hd hr x) (h x _ ⟨sym_graph hd hr x z hx.1,hx.2.2 hr⟩)
    rwa [starRingEnd_self_apply] at hh
  exact symmPart_mem ((blind D S).restrictScalars ℝ).convex h₁ h₂

theorem supported_data (hd : RealDrift ρ D) (hs : SymGraph ρ Δ)
    (hΔ : Δ ⊆ graph D) (hc : IsCompact Δ)
    (hB : B ∈ layerTuples D Δ ρ m) (hf : f ∈ blind D Δ)
    (he : 0 < ε) (hδ : 0 < δ) :
    ∃ (U : Set (X × ℂ)) (A : Tuple X n m) (g : C(X,V n)),
      IsOpen U ∧ Δ ⊆ U ∧ Fixed ρ _ A ∧ dist A B < δ ∧ dist f g < ε ∧
        OnGraph D (graph D ∩ U) n g ∧ ∀ i, OnGraph D (graph D ∩ U) n (A i) := by
  choose C hC hC' using fun i => vanish_approx hΔ hc (fun _ => enough_n _) hδ (hB.2 i)
  let A := symmPart ρ C
  have hv (i) : Vanish D Δ n (A i) := by
    unfold A
    rw [symm_tuple_apply]
    exact (hC' i).average hd hs
  choose W hw hw' hw'' using hv
  obtain ⟨g,hg,V,hv,hv',hg'⟩ := vanish_approx hΔ hc (fun _ => enough_n _) he hf
  refine ⟨V ∩ ⋂ i, W i,A,g,hv.inter (isOpen_iInter_of_finite hw),
    subset_inter hv' (subset_iInter hw'),symmPart_fixed _ _,
    (symmPart_dist hB.1 C).trans_lt ?_,by rwa [dist_comm,dist_eq_norm],
    hg'.mono (fun p hp => ⟨hp.1,hp.2.1⟩),fun i =>
      (hw'' i).mono (fun p hp => ⟨hp.1,mem_iInter.mp hp.2.2 i⟩)⟩
  rw [dist_eq_norm]
  exact (pi_norm_lt_iff hδ).mpr hC

omit [CompactSpace X] in
theorem Mask.keeps (h : Mask ρ Ω Δ U Γ χ) (hf : OnGraph D (graph D ∩ U) n f)
    (hx : (x,z) ∈ graph D) : f x ≡ (χ (x,z) : ℂ) • f x [SMOD lost (op (D x)) z n] := by
  by_cases hp : (x,z) ∈ U
  · have hm := hf x z ⟨hx,hp⟩
    exact (SModEq.zero.mpr hm).trans (SModEq.zero.mpr (Submodule.smul_mem _ _ hm)).symm
  rw [h.fixes _ hp,Complex.ofReal_one,one_smul]

omit [CompactSpace X] in
theorem Mask.off_deep (h : Mask ρ Ω Δ U Γ χ) (hs : Δ ⊆ Ω) (hx : (x,z) ∈ Δ) :
    χ (x,z) = 0 := h.vanishes _ (hs hx) (fun hp => (h.sub hp).2 hx)

end Primary
end Ensemble

