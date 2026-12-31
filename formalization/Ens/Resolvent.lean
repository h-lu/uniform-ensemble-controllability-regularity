module

public import Ens.LocalSupport

/-! Exterior pole set obtained from the resolvent of the coordinate function. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

variable {G H : ℝ → ℝ → ℂ} {h : ℝ → ℂ}

variable {ρ : Prop}

variable {K M : Set ℂ} {y : Dir ρ Z L m} {H : C(Z,Col L m)}

open OAI.CrouzeixHilbert
variable {a₀ γ : ℂ}

def invert (a₀ γ z : ℂ) := γ * (a₀-z)⁻¹

section
variable [CompactSpace K]

def coord : polyAlg K :=
  ⟨Polynomial.X.toContinuousMapOn K,(polynomialFunctions K).le_topologicalClosure (by
    rw [← SetLike.mem_coe, polynomialFunctions_coe]
    exact ⟨Polynomial.X,rfl⟩)⟩

theorem coord_eq (z : K) : (coord (K := K)).val z = z := by simp [coord]

def exterior (K : Set ℂ) [CompactSpace K] : Set ℂ := resolventSet ℂ (coord (K := K))

theorem exterior_sub (K : Set ℂ) [CompactSpace K] : exterior K ⊆ Kᶜ :=
  coordinate_resolventSet_subset_compl (polyAlg K) coord coord_eq

theorem exterior_open (K : Set ℂ) [CompactSpace K] : IsOpen (exterior K) := by
  have : IsClosed (polyAlg K : Set C(K,ℂ)) := (polynomialFunctions K).isClosed_topologicalClosure
  have : CompleteSpace (polyAlg K) := IsClosed.completeSpace_coe
  exact spectrum.isOpen_resolventSet _

theorem exterior_big (hne : K.Nonempty) (h : ‖(coord (K := K))‖ < ‖z‖) : z ∈ exterior K := by
  have : IsClosed (polyAlg K : Set C(K,ℂ)) := (polynomialFunctions K).isClosed_topologicalClosure
  have : CompleteSpace (polyAlg K) := IsClosed.completeSpace_coe
  have : Nonempty K := hne.to_subtype
  have : NormOneClass (polyAlg K) := ⟨by change ‖(1 : C(K,ℂ))‖ = 1; exact norm_one⟩
  exact spectrum.mem_resolventSet_of_norm_lt h

theorem exterior_iff (ha : a₀ ∈ Kᶜ) :
    compactCauchyKernel K ⟨a₀,ha⟩ ∈ polyAlg K ↔ a₀ ∈ exterior K :=
  compactCauchyKernel_mem_iff_resolvent _ _ coord_eq _

theorem exterior_closed (ha : a₀ ∈ Kᶜ) (he : a₀ ∈ closure (exterior K)) :
    a₀ ∈ exterior K := by
  rw [← exterior_iff ha]
  have h : (⟨a₀,ha⟩ : ↥(Kᶜ)) ∈ closure (Subtype.val ⁻¹' (exterior K) : Set ↥(Kᶜ)) := by
    rw [closure_subtype]
    have hs : exterior K ⊆ Subtype.val '' (Subtype.val ⁻¹' (exterior K) : Set ↥(Kᶜ)) :=
      fun x hx => ⟨⟨x,exterior_sub K hx⟩,hx,rfl⟩
    exact closure_mono hs he
  have hsub : (Subtype.val ⁻¹' (exterior K) : Set ↥(Kᶜ)) ⊆
      compactCauchyKernel K ⁻¹' (polyAlg K : Set C(K,ℂ)) :=
    fun z hz => (exterior_iff z.2).mpr hz
  exact closure_minimal hsub ((polynomialFunctions K).isClosed_topologicalClosure.preimage
    (continuous_compactCauchyKernel K)) h

theorem in_alg_poly {f : C(K,ℂ)} (hf : f ∈ polyAlg K) (P : Polynomial ℂ) :
    ∃ g ∈ polyAlg K, ∀ z : K, g z = P.eval (f z) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h k =>
    obtain ⟨g,hg,eg⟩ := h
    obtain ⟨a,ha,ea⟩ := k
    exact ⟨_,(polyAlg K).add_mem hg ha,fun z => by rw [ContinuousMap.add_apply,eval_add,eg,ea]⟩
  | monomial k c =>
    refine ⟨_,(polyAlg K).smul_mem ((polyAlg K).pow_mem hf k) c,fun z => ?_⟩
    rw [ContinuousMap.smul_apply,ContinuousMap.pow_apply,eval_monomial,smul_eq_mul]

theorem pole_approx (ha : a₀ ∈ exterior K) (γ : ℂ) (P : Polynomial ℂ) (he : 0 < ε) :
    ∃ R : Polynomial ℂ, ∀ z ∈ K, ‖R.eval z - P.eval (invert a₀ γ z)‖ < ε := by
  have hh := (exterior_iff (exterior_sub K ha)).mpr ha
  obtain ⟨g,hg,eg⟩ := in_alg_poly ((polyAlg K).smul_mem hh γ) P
  obtain ⟨R,hR⟩ := approx_of_polyAlg hg ε he
  refine ⟨R,fun z hz => ?_⟩
  have h := hR ⟨z,hz⟩
  rw [eg] at h
  exact h

@[simp] theorem jet_once (P : Polynomial ℂ) (z) (i : Fin 1) :
    jet 1 P z i = P.eval z := by
  fin_cases i
  simp [jet_pd]

theorem pole_columns (ha : a₀ ∈ exterior K) (γ : ℂ) (P : Pol m) (he : 0 < ε) :
    ∃ R : Pol m, ∀ z ∈ K, dist (jets 1 R z) (jets 1 P (invert a₀ γ z)) < ε := by
  choose R hR using fun j => pole_approx ha γ (P j) he
  refine ⟨R,fun z hz => ?_⟩
  rw [dist_eq_norm]
  exact (pi_norm_lt_iff he).mpr fun j => (pi_norm_lt_iff he).mpr fun i => by
    simpa [jets] using hR j z hz

end
end Trunc
end Ensemble

