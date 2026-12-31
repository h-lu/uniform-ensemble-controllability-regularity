module

public import Ens.UpperD
public import Ens.StateUpper
public import Ens.FiniteInput

/-! Principal results. The definitions and auxiliary Goal declarations are re-exported from the reviewed Ens.Statement file. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

theorem theoremD :
    ∀ (Q : Set ℂ), Rectangle Q →
    ∀ (d s q : ℕ) (α : ℝ), 0 < d → q ≤ s → α ∈ Icc (0 : ℝ) 1 →
      let b := columnCount d s q α
      (∀ m : ℕ, 0 < m →
        ((∃ F : ℂ → Mat ℂ d m, Regular Q s α (Q.domRestrict F) ∧ ClassicalDense Q q F) ↔ b ≤ m) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
          ((∃ F : ℂ → Mat ℂ d m, Regular Q s α (Q.domRestrict F) ∧ SobolevDense Q q p F) ↔ b ≤ m)) ∧
      (∃ G : ℝ → Mat ℝ d b,
        let F := fun z : ℂ => (G z.im).map Complex.ofReal
        Regular Q s α (Q.domRestrict F) ∧ ClassicalDense Q q F ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ → SobolevDense Q q p F) := by
  intro Q hQ d s q α hd hq ha b
  constructor
  · intro m _
    have hu (hm : b ≤ m) := jetApprox_exists hQ.compact ha hq hm
    constructor
    · constructor
      · rintro ⟨F,hF,h⟩
        exact classical_lower_D hQ hd hq hF h
      · intro hm
        obtain ⟨G,hG,h⟩ := hu hm
        exact ⟨_,hG,h.classical hQ⟩
    · intro p hp hp'
      constructor
      · rintro ⟨F,hF,h⟩
        exact sobolev_lower_D hQ hd hq hp hp' hF h
      · intro hm
        obtain ⟨G,hG,h⟩ := hu hm
        exact ⟨_,hG,h.sobolev hQ hp hp'⟩
  · obtain ⟨G,hG,h⟩ := jetApprox_exists hQ.compact ha hq (le_refl b)
    exact ⟨G,hG,h.classical hQ,fun _ hp hp' => h.sobolev hQ hp hp'⟩

theorem theoremC :
    ∀ (k n m s : ℕ) (α : ℝ), 2 ≤ k → 0 < n → 0 < m → α ∈ Icc (0 : ℝ) 1 →
    ∀ S : Set (Vec ℝ k), IsCompact S → (interior S).Nonempty →
    BothFields fun K _ ι isReal =>
      let possible := stateThreshold k n m s isReal
      let works := fun (A : C(S, Mat K n n)) (B : C(S, Mat K n m)) =>
        Regular S s α A ∧ Regular S s α B ∧ Controllable A B
      ((∃ A B, works A B) ↔ possible) ∧
      (possible → ∃ A B, works A B ∧ SpecialPair ι A B) ∧
      ∀ B₀ : Mat K n m,
        ((∃ A : C(S, Mat K n n), Regular S s α A ∧ Controllable A (ContinuousMap.const S B₀)) ↔
          stateThreshold k n B₀.rank s isReal) := by
  intro k n m s α hk hn _ ha S hc hi
  obtain ⟨hr,hz⟩ := necessary_C hc hi hk hn m s α
  constructor
  · have make {S : Set (Vec ℝ 2)} (h : IsCompact S) (he : True → Even n) :=
      real_template h (he trivial)
    have hf := state_free (s := s) (m := m) (isReal := True) real_transfer hc hn ha make
    refine ⟨⟨hr.1,fun h => ?_⟩,hf,fun B₀ =>
      ⟨hr.2 B₀,state_const real_transfer hc ha make B₀⟩⟩
    obtain ⟨A,B,w,_⟩ := hf h
    exact ⟨A,B,w⟩
  · have make {S : Set (Vec ℝ 2)} (h : IsCompact S) (_ : False → Even n) :=
      complex_template h n
    have hf := state_free (s := s) (m := m) (isReal := False) complex_transfer hc hn ha make
    refine ⟨⟨hz.1,fun h => ?_⟩,hf,fun B₀ =>
      ⟨hz.2 B₀,state_const complex_transfer hc ha make B₀⟩⟩
    obtain ⟨A,B,w,_⟩ := hf h
    exact ⟨A,B,w⟩

theorem theoremB :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (n m : ℕ), 0 < n → 0 < m →
    BothFields fun K _ ι isReal => ∀ A : C(X, Mat K n n),
      PointwiseDiagonalizable ι A → BoundedProjections ι A →
      (minInputs A ≤ m ↔
        maxMultiplicity ι A ≤ m ∧
        (∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ) ∧
        (isReal → RealSpectrumRank ι A m)) := by
  intro X _ _ _ n m _ hm
  have hN := necessary_B X n m hm
  have hS := Primary.sufficient_B X n m hm
  exact ⟨fun A ha hp => ⟨hN.1 A,hS.1 A ha hp⟩,fun A ha hp => ⟨hN.2 A,hS.2 A ha hp⟩⟩

theorem theoremA :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (n : ℕ), 0 < n →
    BothFields fun K _ ι isReal => ∀ A : C(X, Mat K n n),
      let D := maxMultiplicity ι A
      let N := ⨆ z ∈ spectralSet ι A, (fiber ι A z).encard
      (minInputs A < ⊤ ↔ N < ⊤) ∧ (N < ⊤ ↔ D < ⊤) ∧
      (D < ⊤ →
        D ≤ minInputs A ∧ minInputs A ≤ (1 + (Nat.log 2 (maxRootOrder ι A) : ℕ∞)) * (D + 1) ∧
        (BoundedProjections ι A → minInputs A = D ∨ minInputs A = D + 1)) ∧
      ∀ m : ℕ, 0 < m → minInputs A ≤ m →
        let good := {B : C(X, Mat K n m) | Controllable A B}
        IsGδ good ∧ (Dense good ↔ ¬ isReal ∨ NoRealInterval ι A m) := by
  intro X _ _ _ n hn
  have hG := generic_A X n
  constructor
  · intro A
    have h := Primary.finite_bounds (cmatrix_apply A) hn (Primary.cmatrix_real A)
      (lower_real A) (fun B hB hc => Primary.control_real A hB hc)
    exact ⟨h.1,h.2.1,h.2.2,hG.1 A⟩
  · intro A
    have h := Primary.finite_bounds (D := A) (ρ := False) (A := A) (ι := RingHom.id ℂ)
      (fun _ => rfl) hn (fun r => r.elim) (lower_complex A) (fun _ _ hc => ⟨_,hc⟩)
    exact ⟨h.1,h.2.1,h.2.2,hG.2 A⟩

end Ensemble

