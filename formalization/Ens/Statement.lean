module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Finite inputs and sharp regularity thresholds for uniform ensemble controllability

Haibo Lu, Theorems A–D, pp. 2–3 and 40–41. Stage 1 Solution scaffold.
Each Goal is a proposition, with no proof supplied. Compile separately from Challenge.
Controls are common to all parameters. Spectra are complex over either field.
The regularity of coefficients is a neighborhood condition. The two target norms
on a rectangle use different derivative conditions at its boundary.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

/-- Apply a statement to exactly the two scalar fields. The arguments after the
field structure are the embedding into ℂ and the truth value of “the field is real”. -/
def BothFields (claim : ∀ (K : Type) [RCLike K], (K →+* ℂ) → Prop → Prop) : Prop :=
  claim ℝ Complex.ofRealHom True ∧ claim ℂ (RingHom.id ℂ) False

/-- Vectors with the Euclidean norm, including on the complex state space. -/
abbrev Vec (K : Type) [RCLike K] (n : ℕ) := EuclideanSpace K (Fin n)

/-- Matrices with row and column counts in that order. -/
abbrev Mat (K : Type) (n m : ℕ) := Matrix (Fin n) (Fin m) K

variable {X : Type u} [MetricSpace X] {n m : ℕ}

/-- Finitely many constant pieces on [0,T]. Values at the partition points
and outside the interval are immaterial to the endpoint integral. -/
def Step {K : Type} [RCLike K] (T : ℝ) (u : ℝ → Vec K m) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ τ : Fin (N + 1) → ℝ,
    StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = T ∧
    ∀ i : Fin N, ∃ c : Vec K m, ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), u t = c

/-- State at T from zero in (1.1), by the variation of constants formula on p. 5. -/
def endpoint {K : Type} [RCLike K] (A : C(X, Mat K n n)) (B : C(X, Mat K n m))
    (T : ℝ) (u : ℝ → Vec K m) (x : X) : Vec K n :=
  ∫ t in (0 : ℝ)..T, Matrix.toEuclideanLin (NormedSpace.exp ((T - t) • A x))
    (Matrix.toEuclideanLin (B x) (u t))

/-- Uniform ensemble controllability at every prescribed positive time.
The supremum is in the extended nonnegative reals. -/
def Controllable {K : Type} [RCLike K] (A : C(X, Mat K n n)) (B : C(X, Mat K n m)) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ f : C(X, Vec K n), ∀ ε : ℝ, 0 < ε →
    ∃ u : ℝ → Vec K m, Step T u ∧
      (⨆ x : X, ‖endpoint A B T u x - f x‖ₑ) < ENNReal.ofReal ε

/-- Least positive controllable width, with the empty infimum equal to infinity. -/
def minInputs {K : Type} [RCLike K] (A : C(X, Mat K n n)) : ℕ∞ :=
  sInf {w | ∃ m : ℕ, 0 < m ∧ w = (m : ℕ∞) ∧ ∃ B : C(X, Mat K n m), Controllable A B}

variable {K : Type} [RCLike K] (ι : K →+* ℂ) (A : C(X, Mat K n n))

/-- Complex endomorphism of the state at parameter x, also for a real drift. -/
def operator (x : X) : Module.End ℂ (Vec ℂ n) :=
  Matrix.toEuclideanLin ((A x).map ι)

/-- Spectral fibre X_z in (1.2), with one point for each parameter carrying z. -/
def fiber (z : ℂ) : Set X := {x | (operator ι A x).HasEigenvalue z}

/-- Union Y of the complex spectra. -/
def spectralSet : Set ℂ := {z | (fiber ι A z).Nonempty}

/-- The sum d(z) of geometric multiplicities, with an explicit infinite-fibre case. -/
def multiplicity (z : ℂ) : ℕ∞ :=
  if h : (fiber ι A z).Finite then
    ∑ x ∈ h.toFinset, (Module.finrank ℂ ((operator ι A x).eigenspace z) : ℕ∞)
  else ⊤

/-- D is the supremum of d over all spectral values. -/
def maxMultiplicity : ℕ∞ := ⨆ z ∈ spectralSet ι A, multiplicity ι A z

/-- Largest algebraic multiplicity of an individual root of an individual matrix.
All root multiplicities are bounded by the state dimension. -/
def maxRootOrder : ℕ :=
  ⨆ x : X, ⨆ z ∈ spectrum ℂ (operator ι A x), (operator ι A x).charpoly.rootMultiplicity z

/-- A single bound for the oblique projections onto the full primary spaces.
Each fixes its own generalized eigenspace and kills every other one. -/
def BoundedProjections : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, ∀ z ∈ spectrum ℂ (operator ι A x),
    ∃ P : Vec ℂ n →L[ℂ] Vec ℂ n, ‖P‖ ≤ M ∧
      (∀ v, P v ∈ (operator ι A x).maxGenEigenspace z) ∧
      (∀ v ∈ (operator ι A x).maxGenEigenspace z, P v = v) ∧
      ∀ w : ℂ, w ≠ z → ∀ v ∈ (operator ι A x).maxGenEigenspace w, P v = 0

/-- The saturated real spectrum at width m contains no nontrivial interval. -/
def NoRealInterval (m : ℕ) : Prop :=
  ¬ ∃ a b : ℝ, a < b ∧ ∀ t ∈ Icc a b, (t : ℂ) ∈ spectralSet ι A ∧ multiplicity ι A t = m

/-- Theorem A (p. 2). Three finiteness tests, both width estimates and genericity. -/
def theoremAGoal : Prop :=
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
        IsGδ good ∧ (Dense good ↔ ¬ isReal ∨ NoRealInterval ι A m)

/-- Complex diagonalizability at every parameter, expressed by spanning with eigenspaces. -/
def PointwiseDiagonalizable : Prop :=
  ∀ x : X, (⨆ z : ℂ, (operator ι A x).eigenspace z) = ⊤

section LeftRows
variable [CompactSpace X]

/-- The complex Banach dual of the continuous profiles with uniform Euclidean norm. -/
abbrev ProfileDual (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ) :=
  C(X, Vec ℂ n) →L[ℂ] ℂ

/-- The space ℒ_z in (1.4). Row times column is bilinear, without conjugation.
Only finite fibres enter the formula. -/
def leftRows (z : ℂ) : Set (ProfileDual X n) :=
  {ℓ | ∃ h : (fiber ι A z).Finite, ∃ b : X → Fin n → ℂ,
    (∀ x ∈ fiber ι A z, b x ᵥ* (A x).map ι = z • b x) ∧
    ∀ e : C(X, Vec ℂ n), ℓ e = ∑ x ∈ h.toFinset, b x ⬝ᵥ (e x).ofLp}

/-- Bounded Lipschitz separation s_m(z) of (1.5), used only where d(z) = m > 0.
The outer norm constraint is the operator norm on the uniform dual. -/
def separation (z : ℂ) : ℝ≥0∞ :=
  ⨅ ℓ : {ℓ : ProfileDual X n // ℓ ∈ leftRows ι A z ∧ ‖ℓ‖ = 1},
    ⨆ e : {e : C(X, Vec ℂ n) // ‖e‖ ≤ 1 ∧ LipschitzWith 1 e}, ‖ℓ.val e.val‖ₑ

/-- The set K_η of (1.5) at and above the threshold, restricted to saturated fibres. -/
def level (m : ℕ) (η : ℝ) : Set ℂ :=
  {z ∈ spectralSet ι A | multiplicity ι A z = m ∧ ENNReal.ofReal η ≤ separation ι A z}

/-- One continuous real matrix for every real spectral value simultaneously.
The tuple c is exactly its columns included into the complex profile space. -/
def RealSpectrumRank (m : ℕ) : Prop :=
  ∃ B : C(X, Mat ℝ n m), ∃ c : Fin m → C(X, Vec ℂ n),
    (∀ j x i, c j x i = (B x i j : ℂ)) ∧
    ∀ z ∈ spectralSet ι A, z.im = 0 →
      (fiber ι A z).Finite ∧
      InjOn (fun ℓ : ProfileDual X n => fun j => ℓ (c j)) (leftRows ι A z)

end LeftRows

/-- Theorem B (p. 3). The test is on every positive level, in the whole complex plane. -/
def theoremBGoal : Prop :=
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (n m : ℕ), 0 < n → 0 < m →
    BothFields fun K _ ι isReal => ∀ A : C(X, Mat K n n),
      PointwiseDiagonalizable ι A → BoundedProjections ι A →
      (minInputs A ≤ m ↔
        maxMultiplicity ι A ≤ m ∧
        (∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ) ∧
        (isReal → RealSpectrumRank ι A m))

/-- Restriction from an open neighborhood, as on p. 3. For positive α the
order-s derivative satisfies a two-point Hölder bound locally on that neighborhood. -/
def Regular {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set E) (s : ℕ) (α : ℝ) (f : S → V) : Prop :=
  ∃ U : Set E, IsOpen U ∧ S ⊆ U ∧ ∃ g : E → V,
    (∀ x : S, g x = f x) ∧ ContDiffOn ℝ s g U ∧
    (0 < α → ∀ x ∈ U, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (iteratedFDeriv ℝ s g) W)

/-- The three requirements in (1.6), with width or prescribed input rank w. -/
def stateThreshold (k n w s : ℕ) (isReal : Prop) : Prop :=
  k = 2 ∧ s + 2 ≤ w ∧ (isReal → Even n)

variable {k : ℕ}

/-- The special free realization in Theorem C, all properties for the same pair. -/
def SpecialPair (ι : K →+* ℂ) {S : Set (Vec ℝ k)}
    (A : C(S, Mat K n n)) (B : C(S, Mat K n m)) : Prop :=
  (∃ L : Vec ℝ k →ₗ[ℝ] Mat K n n, ∃ a : Mat K n n, ∀ x : S, A x = L x + a) ∧
  ∀ x : S, (A x)ᴴ * A x = A x * (A x)ᴴ ∧ (B x).rank = 1 ∧
    ∀ z ∈ spectrum ℂ (operator ι A x),
      (operator ι A x).charpoly.rootMultiplicity z = 1 ∧ z.re < 0

/-- Theorem C (p. 3). Free coefficients, simultaneous special realization and
the separate criterion for every prescribed constant input, including rank zero. -/
def theoremCGoal : Prop :=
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
          stateThreshold k n B₀.rank s isReal)

section Rectangle

variable {d q : ℕ}

/-- A bounded closed axis-parallel rectangle with positive side lengths. -/
def Rectangle (Q : Set ℂ) : Prop :=
  ∃ a b c e : ℝ, a < b ∧ c < e ∧ Q = {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c e}

/-- An ordered partial derivative in real coordinates. The two directions are
1 and i. At order zero the empty list gives the value of the function. -/
def realPartial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : ℕ} (v : Fin j → Bool) (f : ℂ → V) (z : ℂ) : V :=
  iteratedFDeriv ℝ j f z (fun i => if v i then Complex.I else 1)

/-- Representatives of all partial derivatives of orders 0 through q.
Only the values on the domain of the chosen norm matter. -/
abbrev Jets (d q : ℕ) := (j : Fin (q + 1)) → (Fin j.val → Bool) → ℂ → Vec ℂ d

/-- The derivatives of f on the interior have the indicated continuous
extensions to Q. Values at order zero must coincide with f up to the boundary. -/
def ClassicalData (Q : Set ℂ) (q : ℕ) (f : ℂ → Vec ℂ d) (J : Jets d q) : Prop :=
  ContDiffOn ℝ q f (interior Q) ∧ ∀ j v,
    ContinuousOn (J j v) Q ∧ EqOn (J j v) (realPartial v f) (interior Q) ∧
    (j.val = 0 → EqOn (J j v) f Q)

/-- Weak partials on the open rectangle, tested against all smooth real
functions compactly supported inside it. The vector identities are bilinear.
The measure and all seminorms ignore changes on area-null sets. -/
def SobolevData (Q : Set ℂ) (q : ℕ) (p : ℝ≥0∞) (f : ℂ → Vec ℂ d) (J : Jets d q) : Prop :=
  let μ := volume.restrict (interior Q)
  MemLp f p μ ∧ ∀ j v, MemLp (J j v) p μ ∧
    (j.val = 0 → J j v =ᵐ[μ] f) ∧
    ∀ φ : TestFunction ⟨interior Q, isOpen_interior⟩ ℝ ⊤,
      (∫ z, φ z • J j v z ∂μ) =
        (-1 : ℝ) ^ j.val • (∫ z, realPartial v φ z • f z ∂μ)

/-- The entire polynomial module. The same vector of univariate complex
polynomials is used in every row and at every point. -/
def productProfile (F : ℂ → Mat ℂ d m) (P : Fin m → Polynomial ℂ) (z : ℂ) : Vec ℂ d :=
  Matrix.toEuclideanLin (F z) (WithLp.toLp 2 (fun j => (P j).eval z))

/-- Density in the derivative norm specified by Data and small. All products
belong to that space. For a given target and accuracy one polynomial vector
simultaneously approximates every derivative, including order zero. -/
def DenseProducts (F : ℂ → Mat ℂ d m)
    (Data : (ℂ → Vec ℂ d) → Jets d q → Prop) (small : (ℂ → Vec ℂ d) → ℝ → Prop) : Prop :=
  (∀ P, ∃ J, Data (productProfile F P) J) ∧
  ∀ f J, Data f J → ∀ ε : ℝ, 0 < ε →
    ∃ P H, Data (productProfile F P) H ∧ ∀ j v, small (H j v - J j v) ε

/-- Density in C^q(Q) for the uniform norms on all continuous boundary traces
and interior values of the partial derivatives. -/
def ClassicalDense (Q : Set ℂ) (q : ℕ) (F : ℂ → Mat ℂ d m) : Prop :=
  DenseProducts F (ClassicalData Q q)
    (fun g ε => (⨆ z : Q, ‖g z‖ₑ) < ENNReal.ofReal ε)

/-- Density in W^{q,p} on the interior with respect to planar area. -/
def SobolevDense (Q : Set ℂ) (q : ℕ) (p : ℝ≥0∞) (F : ℂ → Mat ℂ d m) : Prop :=
  DenseProducts F (SobolevData Q q p)
    (fun g ε => eLpNorm g p (volume.restrict (interior Q)) < ENNReal.ofReal ε)

/-- The integer dh + r of (9.1)–(9.2), with an increment only at the Lipschitz endpoint. -/
def columnCount (d s q : ℕ) (α : ℝ) : ℕ :=
  let t := (s + q + if α = 1 then 1 else 0) / 2
  let h := t + 1
  let r := s - t + 1
  d * h + r

/-- Theorem D (pp. 40–41). Each target has this sharp minimum.
At exactly that width a single real matrix function of y works for them all. -/
def theoremDGoal : Prop :=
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
          ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ → SobolevDense Q q p F)

end Rectangle
end Ensemble
