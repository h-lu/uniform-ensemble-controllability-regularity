module

public import Ens.ExtendChoice
public import Mathlib.Analysis.Convex.Contractible

/-! Paths and fillings in the strict case of the direction lemma. -/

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

open Ensemble.Selection

variable {Y : Type*} [MetricSpace Y] {S H W : Set Y} {d : ℕ}
  {R : ColumnsBasis D Γ ρ z k} {J : Ground K ρ}

open unitInterval

variable [NeZero L]

local instance contract_I : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)

theorem strict_connect (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (J : Ground K ρ) (he : 0 < ε) (hB : Fixed ρ _ B) (hr : RankAt D Γ z B)
    (hk : width D Γ z < m)
    (hu : Fixed ρ _ u) (hv : Fixed ρ _ v)
    (h₀ : Choice D Γ B ε z u) (h₁ : Choice D Γ B ε z v) :
    ∃ (g : C(I,Col L m)) (c : ℂ), g 0 = u ∧ g 1 = c • v ∧ c ≠ 0 ∧
      ∀ t, Fixed ρ _ (g t) ∧ Choice D Γ B ε z (g t) := by
  obtain ⟨f,hf⟩ := extend_on ends_finite.isClosed (ends_finite.continuousOn (pairData u v))
  have e₀ := (hf zero_in_ends).trans (pairData_zero ..)
  have e₁ := (hf one_in_ends).trans (pairData_one ..)
  have hp := finrank_pos (R := ℝ) (M := K)
  have hd : Room K (width D Γ z) (m-1) 0 := by
    intro j hj
    rw [zero_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  have hd' : Room K (width D Γ z) m 1 := by
    intro j hj
    have hm := Nat.mul_lt_mul_of_pos_right (show j+1 < m by omega) hp
    rw [Nat.add_mul,one_mul] at hm
    omega
  obtain ⟨g,c,_,hc,hg,hg'⟩ := extend_choices h hz J side_I patches_I hd fits_I hd' hp hk
    f.continuous (fun t ht => ends_cases (P := fun t => Fixed ρ _ (f t))
      (e₀.symm ▸ hu) (e₁.symm ▸ hv) t ht) he hB hr
    (fun t ht => ends_cases (P := fun t => Choice D Γ B ε z (f t))
      (e₀.symm ▸ h₀) (e₁.symm ▸ h₁) t ht)
  exact ⟨g,c 1,by rw [(hg _ zero_in_ends).2,hc 0 rfl,one_smul,e₀],
    by rw [(hg _ one_in_ends).2,e₁],(hg _ one_in_ends).1,hg'⟩

theorem strict_path (h : Setting D Γ ρ L m) (he : 0 < ε)
    (hr : RankAt D Γ z B) (hk : width D Γ z < m)
    (hu : Choice D Γ B ε z u) (hv : Choice D Γ B ε z v) :
    Connects True {u : Col L m | Choice D Γ B ε z u} u v := by
  obtain ⟨g,c,hg,hg',hc,hm⟩ := strict_connect h.forget (fun r => r.elim) groundComplex he
    (fun r => r.elim) hr hk (fun r => r.elim) (fun r => r.elim) hu hv
  exact ⟨c,g,⟨hc,fun ht => (ht trivial).elim⟩,hg,hg',fun t => (hm t).2⟩

theorem strict_fill (h : Setting D Γ ρ L m) (he : 0 < ε)
    (hr : RankAt D Γ z B) (hk : width D Γ z < m) :
    Fillable True {u : Col L m | Choice D Γ B ε z u} := by
  intro a b c d g g' h₁ h₂
  obtain ⟨k,hk₀,hk₁,hk'⟩ := complex_path h₁.scale.1 h₂.scale.1
  let low := ContinuousMap.const I a
  let high : C(I,Col L m) := ⟨fun t => k t • b,k.continuous.smul continuous_const⟩
  obtain ⟨u,hu⟩ := edges (l := low) (r := high) h₁.src
    (by change g 1 = k 0 • b; rw [hk₀]; exact h₁.dst) h₂.src
    (by change g' 1 = k 1 • b; rw [hk₁]; exact h₂.dst)
  obtain ⟨f,hf⟩ := extend_on rim_closed hu.cont
  have hh := hu.congr hf
  have hb : Choice D Γ B ε z b := by
    have hc : Choice D Γ B ε z (c • b) := h₁.dst ▸ h₁.mem 1
    simpa only [inv_smul_smul₀ h₁.scale.1] using hc.scale (inv_ne_zero h₁.scale.1)
  have hmem := hh.maps h₁.mem h₂.mem (fun _ => show Choice D Γ B ε z a from h₁.src ▸ h₁.mem 0)
    (fun t => hb.scale (hk' t))
  obtain ⟨V,p,hp,hp',hv,hv'⟩ := extend_choices h.forget (fun r => r.elim) groundComplex
    side_box patches_box (room_complex (by omega)) fits_box (room_complex (by omega))
    (by simp) hk f.continuous (fun _ _ r => r.elim) he (fun r => r.elim) hr (fun _ h => hmem h)
  let l : C(I,ℂ) := ⟨fun s => p (s,1) * k s,
    (hp.comp_continuous (continuous_id.prodMk continuous_const) top_rim).mul k.continuous⟩
  have heq (q : Box) (h : q ∈ sides) : V q = f q := by
    rw [(hv _ (side_box.subset h)).2,hp' q h,one_smul]
  refine ⟨l,V,fun s => ⟨mul_ne_zero (hv _ (top_rim s)).1 (hk' s),fun ht => (ht trivial).elim⟩,
    ?_,?_,fun s => (heq _ (Or.inr rfl)).trans (hh.bottom s),fun s => ?_,
    fun t => (heq _ (Or.inl zero_in_ends)).trans (hh.left t),
    fun t => (heq _ (Or.inl one_in_ends)).trans (hh.right t),fun t => (hv' t).2⟩
  · change p (0,1) * k 0 = _
    rw [hp' _ (Or.inl zero_in_ends),one_mul,hk₀]
  · change p (1,1) * k 1 = _
    rw [hp' _ (Or.inl one_in_ends),one_mul,hk₁]
  · rw [(hv _ (top_rim s)).2,hh.top]
    exact (mul_smul (p (s,1)) (k s) b).symm

end Primary
end Ensemble

