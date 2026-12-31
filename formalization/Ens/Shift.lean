module

public import Ens.AvoidScreen

/-! Small equivariant shifts of a tuple, with prescribed values and classes. -/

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

theorem shift_extension (hz : IsCompact Z) (he : 0 < ε) (a : C(ℂ,Scalars m))
    (hb : ∀ z ∈ Z, ‖a z‖ < ε)
    (hs : ρ → ∀ z ∈ Z, conj z ∈ Z → a (conj z) = star (a z)) :
    ∃ b : C(ℂ,Scalars m), (∀ z, ‖b z‖ < ε) ∧ EqOn b a Z ∧
      (ρ → ∀ z ∈ Z, b (conj z) = star (a z)) := by
  by_cases hr : ρ
  · let Y := conj ⁻¹' Z
    have hy : IsCompact Y := by
      convert hz.image Complex.continuous_conj using 1
      ext z
      exact ⟨fun h => ⟨conj z,h,starRingEnd_self_apply z⟩,by
        rintro ⟨w,hw,rfl⟩; simpa [Y] using hw⟩
    let g (z : ℂ) := if z ∈ Z then a z else star (a (conj z))
    have hZ : EqOn g a Z := fun z h => by simp [g,h]
    have hY : EqOn g (fun z => star (a (conj z))) Y := by
      intro z h
      unfold g
      split
      · simp only [hs hr z ‹_› h,star_star]
      · rfl
    have hc : ContinuousOn g (Z ∪ Y) :=
      (a.continuous.continuousOn.congr hZ).union_of_isClosed
        ((a.continuous.comp Complex.continuous_conj).star.continuousOn.congr hY)
          hz.isClosed hy.isClosed
    have hm : MapsTo g (Z ∪ Y) (ball 0 ε) := by
      rintro z (h|h)
      · rw [hZ h]
        exact mem_ball_zero_iff.mpr (hb z h)
      · rw [hY h,mem_ball_zero_iff,norm_star]
        exact hb _ h
    obtain ⟨b,hb,hb'⟩ := extend_ball (hz.union hy) hc he hm
    refine ⟨b,fun z => mem_ball_zero_iff.mp (hb' z),fun z h =>
      (hb (Or.inl h)).trans (hZ h),fun _ z h => ?_⟩
    have h' : conj z ∈ Y := by simpa [Y]
    simp only [hb (Or.inr h'),hY h',starRingEnd_self_apply]
  obtain ⟨b,hb,hb'⟩ := extend_ball hz a.continuous.continuousOn he
    (a := 0) (fun z h => mem_ball_zero_iff.mpr (hb z h))
  exact ⟨b,fun z => mem_ball_zero_iff.mp (hb' z),hb,fun h => (hr h).elim⟩

theorem change_screen (h : Setting D Γ ρ L m) (hz : IsCompact Z) (hF : IsClosed F)
    (hsF : SymSet ρ F) (hd : Disjoint F Z)
    (hB : Fixed ρ _ B) (hg : Fixed ρ _ g) (he : 0 < ε)
    (ha : ∀ δ > 0, ∃ a : C(ℂ,Scalars m), (∀ z ∈ Z, ‖a z‖ < δ ∧
       a z ∉ forbidden D Γ Z M g B z) ∧
      (ρ → ∀ z ∈ Z, conj z ∈ Z → a (conj z) = star (a z))) :
    ∃ A : Tuple X n m, A ∈ family D Γ ρ L F B ∧ dist A B < ε ∧ Clear D Γ Z M g A := by
  obtain ⟨N,hN⟩ := h.active
  have hn := hN.pos
  let r := ε / Active.cost n N
  have hr : 0 < r := div_pos he hn
  let δ := (r/2) / (‖g‖+1)
  have hp : 0 < ‖g‖+1 := by positivity
  have hδ : 0 < δ := div_pos (half_pos hr) hp
  obtain ⟨a,ha,hs⟩ := ha δ hδ
  obtain ⟨b,hb,hb',hb''⟩ := shift_extension hz hδ a (fun z h => (ha z h).1) hs
  let G : C(ℂ,Tuple X n m) :=
    ⟨fun z i => B i + b z i • g,by fun_prop⟩
  have hG z : dist (G z) B < r/2 := by
    rw [dist_eq_norm]
    apply (pi_norm_lt_iff (half_pos hr)).mpr
    intro i
    change ‖B i + b z i • g - B i‖ < _
    rw [add_sub_cancel_left,norm_smul]
    exact (mul_le_mul (norm_le_pi_norm _ _) (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _) (norm_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp (hb z))
  let S := Z ∪ {z | ρ ∧ conj z ∈ Z}
  have hS : IsClosed S := hz.isClosed.union
    (isClosed_const.inter (hz.isClosed.preimage Complex.continuous_conj))
  have hFS : Disjoint F S := by
    apply disjoint_left.mpr
    rintro z h (hz | ⟨hr,hz⟩)
    · exact disjoint_left.mp hd h hz
    exact disjoint_left.mp hd (hsF hr z h) hz
  obtain ⟨A,hA,hP,hR⟩ := hN.change (half_pos hr) hF hS hFS G hG
  refine ⟨symmPart ρ A,hP.average h.sym h.drift hsF hB,(symmPart_dist hB A).trans_lt
    (hA.trans_lt ?_),?_⟩
  · exact (lt_div_iff₀' hn).mp (half_lt_self hr)
  have eq (z) (hz : z ∈ Z) (i) :
      symmPart ρ A i ≡ B i + a z i • g [SMOD slice D Γ z L] := by
    have base : A i ≡ B i + a z i • g [SMOD slice D Γ z L] := by
      have e := hR z (Or.inl hz) i
      simpa only [G,ContinuousMap.coe_mk,hb' hz] using e
    have hs : ρ → star (A i) ≡ B i + a z i • g [SMOD slice D Γ z L] := by
      intro hr
      have hm : conj z ∈ S := Or.inr ⟨hr,by rwa [starRingEnd_self_apply]⟩
      have e := star_slice h.drift h.sym hr (SModEq.sub_mem.mp (hR _ hm i))
      rw [starRingEnd_self_apply,star_sub] at e
      apply SModEq.sub_mem.mpr
      simpa only [G,ContinuousMap.coe_mk,hb'' hr z hz,star_add,star_smul,Pi.star_apply,
        star_star,hg hr,show star (B i) = B i from congrFun (hB hr) i] using e
    unfold symmPart
    split
    · exact convex_mod _ _ base (hs ‹_›) (a := (1/2:ℝ)) (b := (1/2:ℝ))
        (by norm_num) (by norm_num) (by norm_num)
    exact base
  rintro ⟨z,p⟩ hp
  have hz : z ∈ Z := hp.1.1
  by_contra! heq
  apply (ha z hz).2
  refine ⟨p,hp,fun i => ?_⟩
  have hh := hp.1.2.2 _ (slice_mono h.positive (SModEq.sub_mem.mp (eq z hz i)))
  change strong p _ = _ at hh
  rw [map_sub,map_add,map_smul,show strong p g = 1 from hp.2,smul_eq_mul,mul_one,
    show strong p _ = 0 from heq i,zero_sub,neg_eq_zero] at hh
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh)

end Primary
end Ensemble

