module

public import Ens.GenerateAll
public import Ens.Necessary

/-! Recovering the uniform control criterion from the graph approximation and real ranks. -/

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

theorem Generates.control (h : Setting D (graph D) ρ L m)
    (hg : Generates D (graph D) L B) : Controllable D (ofColumns B) := by
  apply (controllable_iff_generate D _).mpr
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨M,hM⟩ := h.active
  let δ := ε / Active.cost n M
  have hd : 0 < δ := div_pos he hM.pos
  obtain ⟨P,hP⟩ := hg f δ hd
  refine ⟨form D B P,⟨P,rfl⟩,?_⟩
  rw [dist_comm]
  apply (ContinuousMap.dist_lt_iff he).mpr
  intro x
  obtain ⟨b,hb,hb'⟩ := hM.point (x := x) (v := fun p => form D B P p.1 - f p.1)
    hd (hP x) (fun _ h => h.elim)
  have e : b - (form D B P x - f x) = 0 :=
    joint_zero (h.enough x) fun z hz => SModEq.sub_mem.mp (hb' z hz)
  rw [sub_eq_zero] at e
  rwa [dist_eq_norm,← e,← mul_div_cancel₀ ε hM.pos.ne']

theorem control_real (A : C(X,Mat ℝ n n)) (h : Fixed True _ B)
    (hc : Controllable (cmatrix A) (ofColumns B)) : ∃ C : C(X,Mat ℝ n m), Controllable A C := by
  obtain ⟨C,hC⟩ := fixed_to_real h
  rw [← hC,ofColumns_column] at hc
  exact ⟨C,(controllable_cmatrix_iff _ _).mp hc⟩

theorem start_real {A : C(X,Mat ℝ n n)} (hr : RealSpectrumRank Complex.ofRealHom A m) :
    ∃ B : Tuple X n m, Fixed True _ B ∧
      ∀ z ∈ axisPart True (cmatrix A), RankAt (cmatrix A) (graph (cmatrix A)) z B := by
  obtain ⟨U,B,he,hB⟩ := hr
  refine ⟨B,fun _ => ?_,fun z hz => ?_⟩
  · funext i
    ext x j
    change conj (B i x j) = B i x j
    rw [he,Complex.conj_ofReal]
  by_cases h : z ∈ spectralSet Complex.ofRealHom A
  · obtain ⟨hf,hn⟩ := hB z h hz.2.2
    apply rank_of_joint (cmatrix_apply A)
    refine ⟨hf,?_⟩
    simpa only [testInput,LinearMap.coe_mk,AddHom.coe_mk,column_ofColumns] using hn
  intro ℓ hℓ _
  exact ContinuousLinearMap.ext fun f => hℓ f fun x hx =>
    (h ⟨x,(graph_eq (cmatrix_apply A)).mp hx⟩).elim

theorem full_setting (hD : ∀ x, D x = (A x).map ι) (hd : RealDrift ρ D)
    (hm : 0 < m) (hL : 0 < L) (he : ∀ x, Enough (op (D x)) L)
    (hp : BoundedProjections ι A) (hs : maxMultiplicity ι A ≤ m) :
    Setting D (graph D) ρ L m :=
  ⟨graph_compact D,Subset.rfl,hd,sym_graph hd,hL,hm,size_graph hD hs,regular_bounded hD hp L,he⟩

theorem critical_control (hD : ∀ x, D x = (A x).map ι) (hd : RealDrift ρ D)
    (hm : 0 < m) (ha : PointwiseDiagonalizable ι A) (hp : BoundedProjections ι A)
    (hs : maxMultiplicity ι A ≤ m)
    (ht : ∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ)
    (hB : Fixed ρ _ B₀) (hr : ∀ z ∈ axisPart ρ D, RankAt D (graph D) z B₀) :
    ∃ B : Tuple X n m, Fixed ρ _ B ∧ Controllable D (ofColumns B) := by
  have h := full_setting hD hd hm zero_lt_one (fun x => by
    rw [hD]; exact enough_one (ha x)) hp hs
  obtain ⟨B,hB,hg⟩ := critical_works h (thin_of_levels hD hs hm ht) hB hr
  exact ⟨B,hB,hg.control h⟩

theorem sufficient_B (X : Type u) [MetricSpace X] [CompactSpace X] (n m : ℕ) (hm : 0 < m) :
    BothFields fun K _ ι isReal => ∀ A : C(X,Mat K n n),
      PointwiseDiagonalizable ι A → BoundedProjections ι A →
      maxMultiplicity ι A ≤ m ∧
      (∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ) ∧
      (isReal → RealSpectrumRank ι A m) → minInputs A ≤ m := by
  constructor
  · rintro A ha hp ⟨hs,ht,hr⟩
    obtain ⟨U,hU,hU'⟩ := start_real (hr trivial)
    obtain ⟨B,hB,hc⟩ := critical_control (cmatrix_apply A) (cmatrix_real A) hm ha hp hs ht hU hU'
    exact (minInputs_le_iff A hm).mpr (control_real A hB hc)
  · rintro A ha hp ⟨hs,ht,_⟩
    obtain ⟨B,_,hc⟩ := critical_control (D := A) (ρ := False) (ι := RingHom.id ℂ)
      (A := A) (B₀ := 0) (fun _ => rfl) (fun r => r.elim) hm ha hp hs ht
      (fun r => r.elim) (fun _ h => h.2.1.elim)
    exact (minInputs_le_iff A hm).mpr ⟨_,hc⟩

end Primary
end Ensemble

