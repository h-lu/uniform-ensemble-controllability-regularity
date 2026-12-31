module

public import Ens.Works
public import Ens.ThinSaturation

/-! Polynomial data fixed near a compact set in the critical, order-one case. -/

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

def axisPart (ρ : Prop) (D : C(X,Square n)) := {z ∈ disc D | ρ ∧ z.im = 0}

theorem axis_compact (ρ) (D : C(X,Square n)) : IsCompact (axisPart ρ D) :=
  (disc_compact _).inter_right (isClosed_const.inter (isClosed_eq Complex.continuous_im continuous_const))

theorem axis_sym (ρ) (D : C(X,Square n)) : SymSet ρ (axisPart ρ D) :=
  fun hr z hz => ⟨disc_sym D ρ hr z hz.1,hr,by rw [Complex.conj_im,hz.2.2,neg_zero]⟩

structure PlanarTest (ρ : Prop) (F : Set ℂ) : Prop where
  compact : IsCompact F
  sym : SymSet ρ F
  thin : interior F = ∅
  conn : IsConnected Fᶜ

theorem planar_stiff (ht : ThinTest D m) (hm : 0 < m) (hd : RealDrift ρ D)
    (hb : Fixed ρ _ B) (hM : 0 < M) :
    PlanarTest ρ (stiff D B M ∪ axisPart ρ D) := by
  obtain ⟨hi,hc⟩ := ht B M hM
  have hs := stiff_sym hd hb M
  have hk := stiff_compact D B hm hM.le
  have hA (z) (hz : z ∈ axisPart ρ D) := hz.2.2
  refine ⟨hk.union (axis_compact ρ D),fun hr z hz =>
    hz.elim (fun h => Or.inl (hs hr z h)) (fun h => Or.inr (axis_sym ρ D hr z h)),
    adjoin_thin hk.isClosed hi hA,?_⟩
  by_cases hr : ρ
  · exact adjoin_axis hk (hs hr) hc (axis_compact ρ D) hA
  simpa [axisPart,hr] using hc

theorem PlanarTest.poly (h : PlanarTest ρ F) (G : C(ℂ,Col 1 m)) (he : 0 < ε) :
    ∃ P : Pol m, ∀ z ∈ F, ‖G z - jets 1 P z‖ < ε := by
  let := isCompact_iff_compactSpace.mp h.compact
  let g (j : Fin m) : C(F,ℂ) := ⟨fun z => G z j 0,(continuous_apply _).comp
    ((continuous_apply _).comp (G.continuous.comp continuous_subtype_val))⟩
  choose P hP using fun j => approx_of_polyAlg (lavrentiev h.conn h.thin (g j)) ε he
  refine ⟨P,fun z hz => (pi_norm_lt_iff he).mpr fun j =>
    (pi_norm_lt_iff he).mpr fun i => ?_⟩
  have h := hP j ⟨z,hz⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change ‖G z j 0 - jet 1 (P j) z 0‖ < _
  rw [norm_sub_rev]
  simpa [jet_pd,pd,g] using h

theorem sym_inset (hF : SymSet ρ F) (h : F ⊆ interior Y) :
    ∃ W, IsOpen W ∧ SymSet ρ W ∧ F ⊆ W ∧ W ⊆ Y := by
  by_cases hr : ρ
  · refine ⟨interior Y ∩ (conj ⁻¹' interior Y),
      isOpen_interior.inter (isOpen_interior.preimage Complex.continuous_conj),?_,
      fun z hz => ⟨h hz,h (hF hr z hz)⟩,inter_subset_left.trans interior_subset⟩
    exact fun _ z hz => ⟨hz.2,by simpa using hz.1⟩
  exact ⟨interior Y,isOpen_interior,fun h => (hr h).elim,h,interior_subset⟩

theorem reserve (D : C(X,Square n)) (h : PlanarTest ρ F) (G : C(ℂ,Col 1 m)) (he : 0 < ε) :
    ∃ (P : Pol m) (H : C(disc D,Col 1 m)) (N W : Set ℂ), IsCompact N ∧ IsConnected Nᶜ ∧
      IsOpen W ∧ SymSet ρ W ∧ F ⊆ W ∧ W ⊆ N ∧
      (∀ z : disc D, z.val ∈ N → H z = 0) ∧
      dist (H + jetMap D 1 P) (onDisc D G) < ε := by
  obtain ⟨P,hP⟩ := h.poly G he
  let S := {z | ‖G z - jets 1 P z‖ < ε}
  have hs : IsOpen S := isOpen_lt (G.continuous.sub (jets_cont _ _)).norm continuous_const
  obtain ⟨N,hk,hc,hn,hN⟩ := full_neighborhood h.compact h.conn hs (fun z => hP z)
  obtain ⟨W,hw,hw',hW,hwn⟩ := sym_inset h.sym hn
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed hk.isClosed hs.isClosed_compl
    (disjoint_compl_right.mono_left hN)
  let H : C(disc D,Col 1 m) := ⟨fun z => χ z • (G z - jets 1 P z),
    (χ.continuous.comp continuous_subtype_val).smul
    ((G.continuous.sub (jets_cont _ _)).comp continuous_subtype_val)⟩
  refine ⟨P,H,N,W,hk,hc,hw,hw',hW,hwn,fun z hz => ?_,
    (ContinuousMap.dist_lt_iff he).mpr (fun z => ?_)⟩
  · change χ z • (G z - jets 1 P z) = 0
    rw [show χ z = 0 from h0 hz,zero_smul]
  change dist (χ z • (G z - jets 1 P z) + jets 1 P z) (G z) < ε
  rw [dist_eq_norm,add_sub_assoc,← neg_sub (G z) (jets 1 P z),← sub_eq_add_neg,show ∀ v : Col 1 m, χ z • v - v = (χ z - 1) • v by intro v; rw [sub_smul,one_smul],norm_smul,
    Real.norm_eq_abs]
  by_cases hz : z.val ∈ S
  · have hh := hχ z
    have hb : |χ z-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hh.1,hh.2])
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hz
  simpa only [show χ z = 1 from h1 hz,sub_self,abs_zero,zero_mul] using he

end Primary
end Ensemble
