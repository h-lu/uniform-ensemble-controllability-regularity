module

public import Ens.Layer

/-! A symmetric cutoff separating one compact active part from a deeper layer. -/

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

variable {U W : Set (X × ℂ)}

def flipRoot (p : X × ℂ) := (p.1,conj p.2)

def symOpen (ρ : Prop) (U : Set (X × ℂ)) := {p ∈ U | ρ → flipRoot p ∈ U}

omit [CompactSpace X] in
theorem symOpen_open (ρ : Prop) (ho : IsOpen U) : IsOpen (symOpen ρ U) := by
  by_cases h : ρ
  · have e : symOpen ρ U = U ∩ flipRoot ⁻¹' U := by ext; simp [symOpen,h]
    rw [e]
    exact ho.inter (ho.preimage (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)))
  simpa [symOpen,h]

omit [CompactSpace X] [MetricSpace X] in
theorem symOpen_graph (ρ : Prop) (U : Set (X × ℂ)) : SymGraph ρ (symOpen ρ U) :=
  fun h _ _ hp => ⟨hp.2 h,fun _ => by simpa [flipRoot] using hp.1⟩

omit [CompactSpace X] [MetricSpace X] in
theorem SymGraph.symOpen_sub (h : SymGraph ρ Δ) (hs : Δ ⊆ U) : Δ ⊆ symOpen ρ U :=
  fun ⟨x,z⟩ hz => ⟨hs hz,fun hr => hs (h hr x z hz)⟩

structure Mask (ρ : Prop) (Ω Δ U Γ : Set (X × ℂ)) (χ : C(X × ℂ,ℝ)) : Prop where
  compact : IsCompact Γ
  sub : Γ ⊆ Ω \ Δ
  sym : SymGraph ρ Γ
  scale : ∀ p, χ p ∈ Icc (0:ℝ) 1
  real : ρ → ∀ x z, χ (x,conj z) = χ (x,z)
  vanishes : ∀ p ∈ Ω, p ∉ Γ → χ p = 0
  fixes : ∀ p, p ∉ U → χ p = 1

omit [CompactSpace X] in
theorem mask_exists (hc : IsCompact Ω) (hs : SymGraph ρ Ω)
    (hd : IsClosed Δ) (hd' : SymGraph ρ Δ) (hu : IsOpen U) (hΔ : Δ ⊆ U) :
    ∃ Γ χ, Mask ρ Ω Δ U Γ χ := by
  obtain ⟨W,hw,hw',hw''⟩ := normal_exists_closure_subset hd hu hΔ
  obtain ⟨c,h0,h1,hc'⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hu.isClosed_compl (disjoint_compl_right.mono_left hw'')
  let Γ := Ω \ symOpen ρ W
  let f (p : X × ℂ) := if ρ then max (c p) (c (flipRoot p)) else c p
  have hf : Continuous f := by
    by_cases h : ρ
    · simp only [f,h,↓reduceIte]
      exact c.continuous.max (c.continuous.comp (continuous_fst.prodMk
        (Complex.continuous_conj.comp continuous_snd)))
    simp only [f,h,↓reduceIte]
    exact c.continuous
  refine ⟨Γ,⟨f,hf⟩,hc.diff (symOpen_open ρ hw),fun p h =>
    ⟨h.1,fun h' => h.2 (hd'.symOpen_sub hw' h')⟩,?_,?_,?_,?_,?_⟩
  · intro r x z h
    exact ⟨hs r x z h.1,fun h' => h.2 (by simpa using symOpen_graph ρ W r x _ h')⟩
  · intro p
    change f p ∈ _
    unfold f
    split
    · exact ⟨le_max_of_le_left (hc' p).1,max_le (hc' p).2 (hc' _).2⟩
    exact hc' p
  · intro h x z
    simp [f,h,flipRoot,max_comm]
  · intro p hp h
    have hw : p ∈ symOpen ρ W := by_contra fun hn => h ⟨hp,hn⟩
    change f p = 0
    unfold f
    rw [show c p = 0 from h0 (subset_closure hw.1)]
    split
    · rw [show c (flipRoot p) = 0 from h0 (subset_closure (hw.2 ‹ρ›)),max_self]
    exact rfl
  · intro p hp
    change f p = 1
    unfold f
    rw [show c p = 1 from h1 hp]
    split
    · exact max_eq_left (hc' _).2
    exact rfl

end Primary
end Ensemble

