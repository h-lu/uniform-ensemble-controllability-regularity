module

public import Ens.Half
public import Ens.Requests

/-! Continuous jet directions, with conjugation symmetry in the real case. -/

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

def SymOn (ρ : Prop) (Z : Set ℂ) (v : ℂ → Col L m) : Prop :=
  ρ → ∀ z ∈ Z, v (conj z) = star (v z)

def SymSet (ρ : Prop) (Z : Set ℂ) : Prop :=
  ρ → ∀ z ∈ Z, conj z ∈ Z

def directions (ρ : Prop) (Z : Set ℂ) (L m : ℕ) : Set C(Z,Col L m) :=
  {v | ρ → ∀ z w : Z, w.val = conj z.val → v w = star (v z)}

abbrev Dir (ρ : Prop) (Z : Set ℂ) (L m : ℕ) := ↥(directions ρ Z L m)

theorem directions_closed (ρ Z L m) : IsClosed (directions ρ Z L m) := by
  simp only [directions,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun z => isClosed_iInter fun w =>
    isClosed_iInter fun _ => isClosed_eq (continuous_eval_const w)
      (continuous_star.comp (continuous_eval_const z))

instance [CompactSpace Z] : CompleteSpace (Dir ρ Z L m) := by
  have := directions_closed ρ Z L m
  exact IsClosed.completeSpace_coe

def asDir (ρ : Prop) (Z : Set ℂ) {v : ℂ → Col L m} (hv : ContinuousOn v Z)
    (hs : SymOn ρ Z v) : Dir ρ Z L m :=
  ⟨⟨_,hv.domRestrict⟩,fun h z w e => by
    change v w.val = star (v z.val)
    rw [e,hs h z z.2]⟩

theorem Dir.extend (y : Dir ρ Z L m) (hk : IsCompact Z) (hs : SymSet ρ Z) :
    ∃ v : ℂ → Col L m, Continuous v ∧ SymOn ρ Z v ∧ ∀ z : Z, v z = y.val z := by
  obtain ⟨v,hv,he⟩ := ext_col hk.isClosed.isClosedEmbedding_subtypeVal y.val.continuous
  exact ⟨v,hv,fun h z hz => (he ⟨_,hs h z hz⟩).trans
    ((y.2 h ⟨z,hz⟩ ⟨_,hs h z hz⟩ rfl).trans (congrArg star (he ⟨z,hz⟩).symm)),he⟩

theorem times_cont_on {X : Type*} [TopologicalSpace X] {v : X → Col L m}
    {g : X → Jet L} (hv : Continuous v) (hg : Continuous g) :
    Continuous (fun z => times (v z) (g z)) :=
  times_cont.comp (hv.prodMk hg)

theorem scalar_add (v : Col L m) (a b : Jet L) :
    times v (a+b) = times v a + times v b := by
  funext j
  simp only [times,Pi.add_apply,prod_comm (v j),prod_add]

theorem star_jet (P : Polynomial ℂ) (z : ℂ) :
    jet L (P.map (starRingEnd ℂ)) (conj z) = star (jet L P z) := by
  have he (j) : pd j (P.map (starRingEnd ℂ)) = (pd j P).map (starRingEnd ℂ) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pd_succ,ih,derivative_map,pd_succ]
  funext i
  rw [Pi.star_apply,jet_pd,jet_pd,he,eval_map_apply]
  change conj _ / _ = conj _
  rw [map_div₀,map_natCast]

theorem star_prod (a b : Jet L) : prod (star a) (star b) = star (prod a b) := by
  obtain ⟨P,rfl⟩ := jet_surj 0 a
  obtain ⟨Q,rfl⟩ := jet_surj 0 b
  rw [← star_jet,← star_jet,← jet_mul,← Polynomial.map_mul,star_jet,jet_mul]

theorem star_times (v : Col L m) (a : Jet L) :
    times (star v) (star a) = star (times v a) :=
  funext fun _ => star_prod _ _

theorem star_jets (P : Pol m) (z) :
    jets L (fun j => (P j).map (starRingEnd ℂ)) (conj z) = star (jets L P z) :=
  funext fun _ => star_jet _ _

theorem Dir.dist_lt [CompactSpace Z] (u v : Dir ρ Z L m) (he : 0 < ε) :
    dist u v < ε ↔ ∀ z, dist (u.val z) (v.val z) < ε :=
  ContinuousMap.dist_lt_iff he

theorem Dir.eval_cont [CompactSpace Z] : Continuous fun p : Dir ρ Z L m × Z => p.1.val p.2 :=
  (continuous_subtype_val.comp continuous_fst).eval continuous_snd

end Trunc
end Ensemble

