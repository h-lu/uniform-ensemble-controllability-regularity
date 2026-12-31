module

public import Ens.Reflect

/-! Support of a uniform approximation problem via continuous scalar cutoffs. -/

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

def muted (f : C(ℂ,ℝ)) (H : C(Z,Col L m)) : C(Z,Col L m) :=
  ⟨fun z => f z • H z,(f.continuous.comp continuous_subtype_val).smul H.continuous⟩

structure Cut (K : Set ℂ) (y : Dir ρ Z L m) (f : C(ℂ,ℝ)) : Prop where
  range : ∀ z, f z ∈ Icc 0 1
  approx : ∀ H, CanApprox K y (H - muted f H)

def obstruction (K : Set ℂ) (y : Dir ρ Z L m) :=
  Z ∩ ⋂ f : {f // Cut K y f}, tsupport f.val

theorem obs_sub : obstruction K y ⊆ Z := inter_subset_left

theorem obs_compact (hk : IsCompact Z) : IsCompact (obstruction K y) :=
  hk.inter_right (isClosed_iInter fun _ => isClosed_tsupport _)

theorem Cut.mul {a b : C(ℂ,ℝ)} (ha : Cut K y a) (hb : Cut K y b) : Cut K y (a*b) := by
  refine ⟨fun z => ⟨mul_nonneg (ha.range z).1 (hb.range z).1,
    (mul_le_of_le_one_left (hb.range z).1 (ha.range z).2).trans (hb.range z).2⟩,
    fun H => ?_⟩
  have he : H - muted (a*b) H = (H-muted b H) + (muted b H - muted a (muted b H)) := by
    rw [sub_add_sub_cancel]
    congr 1
    apply ContinuousMap.ext
    intro z
    simp [muted,mul_smul]
  rw [he]
  exact (hb.approx H).add (ha.approx _)

theorem Cut.one : Cut K y 1 := by
  refine ⟨fun _ => ⟨zero_le_one,le_rfl⟩,fun H ε he =>
    ⟨0,0,fun _ _ => rfl,fun z => ?_⟩⟩
  simpa [muted] using he

theorem cut_off (hk : IsCompact M) (hm : M ⊆ Z) (hd : Disjoint M (obstruction K y)) :
    ∃ f, Cut K y f ∧ EqOn f 0 M := by
  refine hk.induction_on (p := fun S => ∃ f, Cut K y f ∧ EqOn f 0 S)
    ⟨1,Cut.one,eqOn_empty _ _⟩ ?_ ?_ ?_
  · exact fun _ _ hs ⟨f,hf,he⟩ => ⟨f,hf,he.mono hs⟩
  · rintro A B ⟨f,hf,he⟩ ⟨g,hg,hg'⟩
    refine ⟨_,hf.mul hg,fun z hz => ?_⟩
    rcases hz with hz|hz
    · rw [ContinuousMap.mul_apply,he hz,Pi.zero_apply,zero_mul]
    · rw [ContinuousMap.mul_apply,hg' hz,Pi.zero_apply,mul_zero]
  · intro z hz
    have h : z ∉ ⋂ f : {f // Cut K y f}, tsupport f.val :=
      fun h => disjoint_left.mp hd hz ⟨hm hz,h⟩
    rw [mem_iInter] at h
    obtain ⟨f,hf⟩ := not_forall.mp h
    exact ⟨{x | f.val x = 0},mem_nhdsWithin_of_mem_nhds
      (notMem_tsupport_iff_eventuallyEq.mp hf),_,f.2,fun _ h => h⟩

theorem obs_outside {U : Set ℂ} (ho : IsOpen U)
    (h : ∀ H : C(Z,Col L m), (∀ x : Z, x.val ∉ U → H x = 0) → CanApprox K y H) :
    Disjoint U (obstruction K y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨V,hv,hv',hvu⟩ := normal_exists_closure_subset isClosed_singleton ho
    (singleton_subset_iff.mpr hz)
  obtain ⟨f,h0,h1,hf⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hvu)
  have hc : Cut K y f := by
    refine ⟨hf,fun H => h _ fun x hx => ?_⟩
    simp [muted,h1 (show x.val ∈ Uᶜ from hx)]
  have he : (f : ℂ → ℝ) =ᶠ[𝓝 z] 0 :=
    eventuallyEq_of_mem (hv.mem_nhds (hv' (mem_singleton _))) (h0.mono subset_closure)
  exact (notMem_tsupport_iff_eventuallyEq.mpr he)
    (mem_iInter.mp hz'.2 ⟨f,hc⟩)

theorem CanApprox.plus_mix (h : CanApprox K y H) (A : Pol m) (c : C(ℂ,Jet L))
    (hc : EqOn c 0 K) : CanApprox K y (H + mixMap y A c) :=
  h.add (fun ε he => ⟨A,c,hc,fun _ => by rwa [dist_self]⟩)


theorem on_obstruction [CompactSpace Z]
    (h : ∀ ε > 0, ∃ (A : Pol m) (c : C(ℂ,Jet L)), EqOn c 0 K ∧
      ∀ z : Z, z.val ∈ obstruction K y → dist (mixMap y A c z) (H z) < ε) :
    CanApprox K y H := by
  intro ε he
  obtain ⟨A,c,hc,hA⟩ := h _ (half_pos he)
  let G := H - mixMap y A c
  let E := {z : Z | ε/2 ≤ ‖G z‖}
  have he' : IsCompact E := (isClosed_le continuous_const G.continuous.norm).isCompact
  have hd : Disjoint (Subtype.val '' E) (obstruction K y) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hy
    apply not_lt_of_ge (show ε/2 ≤ ‖G z‖ from hz)
    rw [show G z = H z - mixMap y A c z from rfl,← dist_eq_norm,dist_comm]
    exact hA z hy
  obtain ⟨f,hf,h0⟩ := cut_off (he'.image continuous_subtype_val)
    (fun _ ⟨x,_,e⟩ => e ▸ x.2) hd
  obtain ⟨B,b,hb,hB⟩ := ((hf.approx G).plus_mix A c hc) _ (half_pos he)
  refine ⟨B,b,hb,fun z => (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hB z) ?_).trans_eq (add_halves _))⟩
  rw [sub_add_eq_add_sub,show G + mixMap y A c = H from sub_add_cancel _ _,
    ContinuousMap.sub_apply,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  change ‖f z • G z‖ < ε/2
  by_cases hz : z ∈ E
  · rw [h0 (mem_image_of_mem _ hz),Pi.zero_apply,zero_smul,norm_zero]
    exact half_pos he
  · rw [norm_smul,Real.norm_of_nonneg (hf.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.range _).2).trans_lt (lt_of_not_ge hz)

theorem zero_on_obs [CompactSpace Z] (h : ∀ z : Z, z.val ∈ obstruction K y → H z = 0) :
    CanApprox K y H := by
  refine on_obstruction fun ε he => ⟨0,0,fun _ _ => rfl,fun z hz => ?_⟩
  simpa [h z hz] using he

end Trunc
end Ensemble

