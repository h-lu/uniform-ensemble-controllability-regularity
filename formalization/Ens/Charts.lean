module

public import Ens.SimpleRoot
public import Mathlib.Topology.Compactness.Lindelof

/-! A countable closed cover by local spectral branches, allowing repeated eigenvalues. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {n : ℕ}

/-- A compact patch carrying one smooth branch in the prescribed closed set of roots. -/
structure RootPatch (n : ℕ) (W : Set ℂ) where
  domain : Set (Mat ℂ n n)
  branch : Mat ℂ n n → ℂ
  compact : IsCompact domain
  smooth : ∀ M ∈ domain, ContDiffAt ℝ ⊤ branch M
  root : ∀ M ∈ domain, M.charpoly.IsRoot (branch M)
  mem : ∀ M ∈ domain, branch M ∈ W

private theorem nd_props (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : LocallyCompactSpace E ∧ SecondCountableTopology E :=
  ⟨inferInstance, inferInstance⟩

theorem root_patches_at (n r : ℕ) {W : Set ℂ} (hW : IsClosed W) :
    ∃ I : Type, Countable I ∧ ∃ P : I → RootPatch n W,
      ∀ M : Mat ℂ n n, ∀ z ∈ W, M.charpoly.IsRoot z → rootEqn r (M,z) = 0 →
        rootEqn (r+1) (M,z) ≠ 0 → ∃ i, M ∈ (P i).domain := by
  have hl : LocallyCompactSpace (Mat ℂ n n × ℂ) := (nd_props _).1
  have hcount : SecondCountableTopology (Mat ℂ n n × ℂ) := (nd_props _).2
  let T : Set (Mat ℂ n n × ℂ) := {u | rootEqn r u = 0 ∧ rootEqn (r+1) u ≠ 0}
  have hh (u : T) : ∃ (K : Set (Mat ℂ n n × ℂ)) (g : Mat ℂ n n → ℂ),
      IsCompact K ∧ (u : Mat ℂ n n × ℂ) ∈ interior K ∧
      ∀ v ∈ K, ContDiffAt ℝ ⊤ g v.1 ∧ (rootEqn r v = 0 → g v.1 = v.2) := by
    obtain ⟨g,hg⟩ := root_chart (n := n) r u.val u.property.1 u.property.2
    obtain ⟨A,hA,ho,hu⟩ := mem_nhds_iff.mp hg
    obtain ⟨K,hK,hint,hsub⟩ := exists_compact_subset ho hu
    exact ⟨K,g,hK,hint,fun _ hv => hA (hsub hv)⟩
  choose K g hK hu hg using hh
  have hc : T ⊆ ⋃ u : T, interior (K u) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩
  obtain ⟨s,hs,hsub⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover
    _ (fun _ => isOpen_interior) hc
  let R : Set (Mat ℂ n n × ℂ) :=
    {u | rootEqn r u = 0} ∩ {u | rootEqn 0 u = 0} ∩ Prod.snd ⁻¹' W
  have hR : IsClosed R := ((isClosed_eq (rootEqn_smooth r).continuous continuous_const).inter
    (isClosed_eq (rootEqn_smooth 0).continuous continuous_const)).inter
      (hW.preimage continuous_snd)
  let P (i : s) : RootPatch n W :=
    { domain := Prod.fst '' (K i ∩ R)
      branch := g i
      compact := ((hK i).inter_right hR).image continuous_fst
      smooth := by
        rintro _ ⟨v,⟨hv,_⟩,rfl⟩
        exact (hg i v hv).1
      root := by
        rintro _ ⟨v,⟨hv,⟨hr,h0⟩,_⟩,rfl⟩
        rw [(hg i v hv).2 hr]
        exact h0
      mem := by
        rintro _ ⟨v,⟨hv,⟨hr,_⟩,hw⟩,rfl⟩
        rw [(hg i v hv).2 hr]
        exact hw }
  refine ⟨s,hs,P,fun M z hz hm hr hn => ?_⟩
  obtain ⟨i,hi,hk⟩ := mem_iUnion₂.mp (hsub (show (M,z) ∈ T from ⟨hr,hn⟩))
  exact ⟨⟨i,hi⟩,(M,z),⟨interior_subset hk,⟨hr,hm⟩,hz⟩,rfl⟩

theorem root_patches (n : ℕ) {W : Set ℂ} (hW : IsClosed W) :
    ∃ I : Type, Countable I ∧ ∃ P : I → RootPatch n W,
      ∀ M : Mat ℂ n n, (∃ z ∈ W, M.charpoly.IsRoot z) → ∃ i, M ∈ (P i).domain := by
  choose I hI P hP using fun r => root_patches_at n r hW
  let _ : ∀ r, Countable (I r) := hI
  refine ⟨Σ r, I r,inferInstance,fun i => P i.1 i.2, ?_⟩
  rintro M ⟨z,hz,hm⟩
  obtain ⟨r,hr,hn⟩ := isolate_derivative M.charpoly_monic.ne_zero hm
  obtain ⟨i,hi⟩ := hP r M z hz hm hr hn
  exact ⟨⟨r,i⟩,hi⟩

theorem operator_charpoly {X : Type u} [MetricSpace X] {K : Type} [RCLike K] (ι : K →+* ℂ)
    (A : C(X,Mat K n n)) (x : X) :
    (operator ι A x).charpoly = ((A x).map ι).charpoly :=
  Matrix.charpoly_toLin _ (EuclideanSpace.basisFun _ _).toBasis

theorem fiber_iff {X : Type u} [MetricSpace X] {K : Type} [RCLike K] (ι : K →+* ℂ)
    (A : C(X,Mat K n n)) (x : X) (z : ℂ) :
    x ∈ fiber ι A z ↔ ((A x).map ι).charpoly.IsRoot z := by
  change (operator ι A x).HasEigenvalue z ↔ _
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,operator_charpoly]

end Ensemble

