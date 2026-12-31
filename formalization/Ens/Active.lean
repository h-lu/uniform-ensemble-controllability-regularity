module

public import Ens.Joint
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Semicontinuity.Michael

/-! Lifting active spectral data with an explicit uniform bound. -/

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

variable {Ω : Set (X × ℂ)} {v : X × ℂ → V n}

def Solves (D : C(X,Square n)) (Ω : Set (X × ℂ)) (L : ℕ)
    (v : X × ℂ → V n) (x : X) (b : V n) :=
  ∀ z, (x,z) ∈ Ω → b ≡ v (x,z) [SMOD lost (op (D x)) z L]

structure Active (D : C(X,Square n)) (Γ Λ Ω : Set (X × ℂ)) (L : ℕ) (M : ℝ) : Prop where
  graph_sub : Ω ⊆ graph D
  union_eq : Γ ∪ Λ = Ω
  keys : IsCompact Γ
  rest : IsCompact Λ
  regular : Regular D Γ Ω L M
  enough : ∀ x, Enough (op (D x)) L

namespace Active

def cost (n : ℕ) (M : ℝ) := 1 + n*M

theorem pos (h : Active D Γ Λ Ω L M) : 0 < cost n M := by
  have := h.regular.bound
  unfold cost
  positivity

theorem point (h : Active D Γ Λ Ω L M) (he : 0 < ε)
    (hs : ∀ z, (x,z) ∈ Γ → Near (lost (op (D x)) z L) (v (x,z)) ε)
    (h0 : ∀ z, (x,z) ∈ Λ → v (x,z) ∈ lost (op (D x)) z L) :
    ∃ b, ‖b‖ < cost n M * ε ∧ Solves D Ω L v x b := by
  have hm := h.regular.bound
  have hsub : Γ ⊆ Ω := subset_union_left.trans_eq h.union_eq
  have hf : {z | (x,z) ∈ Γ}.Finite := (graph_fin D x).subset fun _ h' =>
    h.graph_sub (hsub h')
  let s := hf.toFinset
  have hz (z) : z ∈ s ↔ (x,z) ∈ Γ := hf.mem_toFinset
  have aux (z) (hz' : z ∈ s) : ∃ b, ‖b‖ ≤ M * ε ∧
      b ≡ v (x,z) [SMOD lost (op (D x)) z L] ∧
      ∀ w, (x,w) ∈ Ω → z ≠ w → b ∈ lost (op (D x)) w L := by
    obtain ⟨a,ha,hv⟩ := hs z ((hz z).mp hz')
    obtain ⟨b,hb,heq,hw⟩ := h.regular.lift _ _ ((hz z).mp hz') a
    exact ⟨b,hb.trans (mul_le_mul_of_nonneg_left ha.le (by linarith)),heq.trans hv.symm,hw⟩
  choose! b hb hv hw using aux
  refine ⟨∑ z ∈ s, b z,?_,fun w hw' => ?_⟩
  · have hcard := count_slice D (x := x) (s := s) (fun z h' => h.graph_sub (hsub ((hz _).mp h')))
    calc
      _ ≤ ∑ z ∈ s, ‖b z‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ s, M * ε := Finset.sum_le_sum hb
      _ = s.card * (M * ε) := by simp
      _ ≤ n * (M * ε) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ < cost n M * ε := by unfold cost; linarith
  by_cases hw'' : w ∈ s
  · have hsum : ∑ z ∈ s, b z ≡ ∑ z ∈ s, (if z = w then b w else 0)
        [SMOD lost (op (D x)) w L] := by
      refine SModEq.sum fun z hz' => ?_
      split
      · subst z; rfl
      · exact SModEq.zero.mpr (hw z hz' w hw' ‹_›)
    rw [Finset.sum_ite_eq' _ w,ite_eq_left hw''] at hsum
    exact hsum.trans (hv w hw'')
  have hΛ := (show (x,w) ∈ Γ ∪ Λ from h.union_eq.symm ▸ hw').resolve_left
    (fun h' => hw'' ((hz w).mpr h'))
  exact (SModEq.zero.mpr (Submodule.sum_mem _ fun z hz' =>
    hw z hz' w hw' (fun e => hw'' (e ▸ hz')))).trans (SModEq.zero.mpr (h0 _ hΛ)).symm


variable [CompactSpace X]

theorem lower (h : Active D Γ Λ Ω L M) (hv : Continuous v)
    (h0 : ∀ y z, (y,z) ∈ Λ → v (y,z) ∈ lost (op (D y)) z L) :
    LowerHemicontinuous fun y => {b | Solves D Ω L v y b} := by
  apply lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a,ha,hU⟩
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hu _ hU
  have hsub : Λ ⊆ Ω := subset_union_right.trans_eq h.union_eq
  obtain ⟨g,he,S,hs,hx,hg⟩ := extend_joint (hsub.trans h.graph_sub) (h.enough x) (a := a)
    (fun w hw => SModEq.zero.mp ((ha w (hsub hw)).trans (SModEq.zero.mpr (h0 x w hw))))
  let δ := r/2 / cost n M
  have hd : 0 < δ := div_pos (half_pos hr) h.pos
  let u : X × ℂ → V n := fun p => v p - g p.1
  have hc := hv.sub (g.continuous.comp (continuous_fst (Y := ℂ)))
  have ho := above_open h.keys (near_open (D.continuous.comp continuous_fst) continuous_snd hc L δ)
  have hv' : ∀ᶠ y in 𝓝 x, ∀ z, (y,z) ∈ Γ → Near (lost (op (D y)) z L) (u (y,z)) δ := by
    apply ho.mem_nhds
    intro z hz
    apply near_of_mem _ hd
    change v (x,z) - g x ∈ _
    rw [he,← SModEq.sub_mem]
    exact (ha z (h.union_eq ▸ Or.inl hz)).symm
  have hw := above_open (P := fun p => p.2 ∈ S) h.rest (hs.preimage continuous_snd)
  have hdg : ∀ᶠ y in 𝓝 x, dist (g y) a < r/2 :=
    (g.continuous.continuousAt.dist continuousAt_const).eventually
      (gt_mem_nhds (by simpa only [he,dist_self] using half_pos hr))
  filter_upwards [hv',hw.mem_nhds hx,hdg] with y hy hys hyd
  obtain ⟨b,hb,hb'⟩ := h.point (v := u) hd hy (fun z hz =>
    Submodule.sub_mem _ (h0 _ _ hz) (hg _ _ (h.graph_sub (hsub hz)) (hys _ hz)))
  have hb : ‖b‖ < r/2 := by rwa [show δ = _ from rfl,mul_div_cancel₀ _ h.pos.ne'] at hb
  refine ⟨b+g y,fun z hz => ?_,hr' ?_⟩
  · simpa only [u,sub_add_cancel] using (hb' z hz).add (SModEq.rfl (x := g y))
  · rw [mem_ball,dist_eq_norm,add_sub_assoc]
    rw [dist_eq_norm] at hyd
    exact (norm_add_le _ _).trans_lt (by linarith)

end Active


theorem solve_convex (D : C(X,Square n)) (Ω : Set (X × ℂ)) (L : ℕ)
    (v : X × ℂ → V n) (x : X) : Convex ℝ {b | Solves D Ω L v x b} := by
  intro a ha b hb c d hc hd he z hz
  exact convex_mod _ _ (ha z hz) (hb z hz) hc hd he

theorem solve_closed (D : C(X,Square n)) (Ω : Set (X × ℂ)) (L : ℕ)
    (v : X × ℂ → V n) (x : X) : IsClosed {b | Solves D Ω L v x b} := by
  simp only [Solves,SModEq.sub_mem,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    Submodule.isClosed_of_finiteDimensional (lost _ _ _) |>.preimage (continuous_id.sub continuous_const)

variable [CompactSpace X]

theorem small_selection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → Set E} (h : LowerHemicontinuous F) (hf : ∀ x, IsClosed (F x))
    (hc : ∀ x, Convex ℝ (F x)) (he : 0 ≤ ε) (hp : ∀ x, ∃ b ∈ F x, ‖b‖ < ε) :
    ∃ g : C(X,E), ‖g‖ ≤ ε ∧ ∀ x, g x ∈ F x := by
  let G (x) := closure (F x ∩ ball 0 ε)
  have hG : LowerHemicontinuous G := by
    apply lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr
    intro U hu
    convert lowerHemicontinuous_iff_isOpen_inter_nonempty.mp h _
      ((isOpen_ball (x := (0:E)) (ε := ε)).inter hu) using 1
    ext x
    constructor
    · rintro ⟨a,ha,ha'⟩
      obtain ⟨b,hb,hb',hb''⟩ := mem_closure_iff.mp ha U hu ha'
      exact ⟨b,hb',hb'',hb⟩
    · rintro ⟨a,ha,ha',ha''⟩
      exact ⟨a,subset_closure ⟨ha,ha'⟩,ha''⟩
  obtain ⟨g,hg,hg'⟩ := hG.exists_continuous_selection (fun x => by
      obtain ⟨a,ha,ha'⟩ := hp x
      exact ⟨a,subset_closure ⟨ha,mem_ball_zero_iff.mpr ha'⟩⟩)
    (fun x => ((hc x).inter (convex_ball _ _)).closure) (fun _ => isClosed_closure)
  exact ⟨⟨g,hg⟩,(ContinuousMap.norm_le _ he).mpr fun x => mem_closedBall_zero_iff.mp
    (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall (hg' x)),
    fun x => closure_minimal inter_subset_left (hf x) (hg' x)⟩

theorem Active.lift (h : Active D Γ Λ Ω L M) (hv : Continuous v) (he : 0 < ε)
    (hs : ∀ x z, (x,z) ∈ Γ → Near (lost (op (D x)) z L) (v (x,z)) ε)
    (h0 : ∀ y z, (y,z) ∈ Λ → v (y,z) ∈ lost (op (D y)) z L) :
    ∃ g : C(X,V n), ‖g‖ ≤ Active.cost n M * ε ∧ ∀ x, Solves D Ω L v x (g x) := by
  apply small_selection (h.lower hv h0) (solve_closed _ _ _ _) (solve_convex _ _ _ _)
    (mul_nonneg h.pos.le he.le)
  intro x
  obtain ⟨b,hb,hb'⟩ := h.point (v := v) he (hs x) (h0 x)
  exact ⟨b,hb',hb⟩

end Primary
end Ensemble
