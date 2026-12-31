module

public import Ens.LipParts
public import Ens.Partial

/-! A ring of scalar coefficients with the extra Lipschitz control at the endpoint. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {K U : Set ℂ} {s k : ℕ} {α : ℝ} {f g : ℂ → ℂ}


theorem lip_copy {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {S : Set X}
    {f g : X → Y} {L : ℝ≥0} (hf : LipschitzOnWith L f S) (he : EqOn f g S) :
    LipschitzOnWith L g S := by
  intro x hx y hy
  rw [← he hx,← he hy]
  exact hf hx hy

theorem lip_mul_compact (hK : IsCompact K) {A B : ℝ≥0}
    (hf : LipschitzOnWith A f K) (hg : LipschitzOnWith B g K) :
    ∃ C, LipschitzOnWith C (fun x => f x * g x) K := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨a.toNNReal * B + A * b.toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm,show f x * g x - f y * g y =
    f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul ((ha x hx).trans (Real.le_coe_toNNReal _))
    (hg.norm_sub_le hx hy) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.norm_sub_le hx hy) ((hb y hy).trans (Real.le_coe_toNNReal _))
      (norm_nonneg _) (by positivity))).trans ?_
  simp only [NNReal.coe_add,NNReal.coe_mul]
  exact le_of_eq (by ring)

def JetCoeff (U K : Set ℂ) (k : ℕ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ k f U ∧ (α = 1 → ∃ L, LipschitzOnWith L (dbJ k f) K)

structure CoeffPatch (U K : Set ℂ) : Prop where
  opened : IsOpen U
  sub : K ⊆ U
  compact : IsCompact K
  convex : Convex ℝ K

theorem jetCoeff_lower (h : CoeffPatch U K) (hf : ContDiffOn ℝ s f U) (hk : k < s) :
    JetCoeff U K k α f := by
  refine ⟨hf.of_le (by exact_mod_cast hk.le),fun _ => ?_⟩
  exact ((dbJ_smooth h.opened hf (k := 1) (j := k) (by omega)).mono h.sub).exists_lipschitzOnWith
    (by simp) h.convex h.compact

theorem JetCoeff.db (h : CoeffPatch U K) (hf : JetCoeff U K (k+1) α f) :
    JetCoeff U K k α (Ensemble.db f) := ⟨db_smooth h.opened hf.1 (by simp),hf.2⟩

theorem JetCoeff.congr (h : CoeffPatch U K) (hf : JetCoeff U K k α f) (he : EqOn f g U) :
    JetCoeff U K k α g := by
  refine ⟨hf.1.congr he.symm,fun ha => ?_⟩
  obtain ⟨L,hL⟩ := hf.2 ha
  exact ⟨L,lip_copy hL ((dbJ_congr h.opened he k).mono h.sub)⟩

theorem JetCoeff.sub (h : CoeffPatch U K) (hf : JetCoeff U K k α f)
    (hg : JetCoeff U K k α g) : JetCoeff U K k α (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1,fun ha => ?_⟩
  obtain ⟨L,hL⟩ := hf.2 ha
  obtain ⟨M,hM⟩ := hg.2 ha
  exact ⟨_,lip_copy (hL.sub hM) ((dbJ_sub h.opened hf.1 hg.1 le_rfl).symm.mono h.sub)⟩

theorem JetCoeff.neg (h : CoeffPatch U K) (hf : JetCoeff U K k α f) :
    JetCoeff U K k α (fun x => -f x) := by
  simpa only [zero_sub] using (jetCoeff_lower (α := α) h
    (contDiffOn_const (c := (0:ℂ))) (Nat.lt_succ_self k)).sub h hf

theorem JetCoeff.add (h : CoeffPatch U K) (hf : JetCoeff U K k α f)
    (hg : JetCoeff U K k α g) : JetCoeff U K k α (fun x => f x + g x) := by
  simpa only [sub_neg_eq_add] using hf.sub h (hg.neg h)

theorem JetCoeff.mul (h : CoeffPatch U K) (hf : JetCoeff U K k α f)
    (hg : JetCoeff U K k α g) : JetCoeff U K k α (fun x => f x * g x) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1,fun ha => ?_⟩
    obtain ⟨A,hA⟩ := hf.2 ha
    obtain ⟨B,hB⟩ := hg.2 ha
    exact lip_mul_compact h.compact hA hB
  | succ k ih =>
    have hf' := jetCoeff_lower (α := α) h hf.1 (Nat.lt_succ_self k)
    have hg' := jetCoeff_lower (α := α) h hg.1 (Nat.lt_succ_self k)
    have hh := (ih (hf.db h) hg').add h (ih hf' (hg.db h))
    have hd : JetCoeff U K k α (Ensemble.db (fun x => f x * g x)) := by
      refine hh.congr h (fun z hz => ?_)
      exact (db_mul ((hf.1.contDiffAt (h.opened.mem_nhds hz)).differentiableAt (by simp))
        ((hg.1.contDiffAt (h.opened.mem_nhds hz)).differentiableAt (by simp))).symm
    exact ⟨hf.1.mul hg.1,hd.2⟩

def jetRing (h : CoeffPatch U K) (k : ℕ) (α : ℝ) : Subring (ℂ → ℂ) where
  carrier := {f | JetCoeff U K k α f}
  one_mem' := jetCoeff_lower h contDiffOn_const (Nat.lt_succ_self k)
  zero_mem' := jetCoeff_lower h contDiffOn_const (Nat.lt_succ_self k)
  add_mem' := JetCoeff.add h
  neg_mem' := JetCoeff.neg h
  mul_mem' := JetCoeff.mul h

end Ensemble

