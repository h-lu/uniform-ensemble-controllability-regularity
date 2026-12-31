module

public import Ens.RowBasis

/-! Continuous action of a constant jet on representatives. -/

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

def scaleJ (D : C(X,Square n)) (z : ℂ) (c : Jet L) : C(X,V n) →ₗ[ℂ] C(X,V n) where
  toFun f := ⟨fun x => evalJet (op (D x)) z c (f x),
    evalJet_cont D.continuous continuous_const continuous_const f.continuous⟩
  map_add' f g := ContinuousMap.ext fun x => map_add (evalJet (op (D x)) z c) (f x) (g x)
  map_smul' s f := ContinuousMap.ext fun x => map_smul (evalJet (op (D x)) z c) s (f x)

def appJ (D : C(X,Square n)) (z : ℂ) (B : Tuple X n m) : Col L m →ₗ[ℂ] C(X,V n) where
  toFun u := ⟨fun x => combine (op (D x)) z (atX B x) u,
    combine_cont D.continuous continuous_const (atX_cont B) continuous_const⟩
  map_add' _ _ := ContinuousMap.ext fun _ => combine_add _ _ _ _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => combine_smul _ _ _ _ _

omit [CompactSpace X] in
section

@[simp] theorem appJ_apply (D : C(X,Square n)) (z) (B : Tuple X n m) (u : Col L m) (x) :
    appJ D z B u x = combine (op (D x)) z (atX B x) u := rfl

@[simp] theorem scaleJ_apply (D : C(X,Square n)) (z) (c : Jet L) (f) (x) :
    scaleJ D z c f x = evalJet (op (D x)) z c (f x) := rfl

theorem appJ_plus (D : C(X,Square n)) (z) (B C : Tuple X n m) (u : Col L m) :
    appJ D z (B+C) u = appJ D z B u + appJ D z C u :=
  ContinuousMap.ext fun x => combine_plus _ _ (atX B x) (atX C x) _

theorem appJ_diff (D : C(X,Square n)) (z) (B C : Tuple X n m) (u : Col L m) :
    appJ D z (B-C) u = appJ D z B u - appJ D z C u :=
  eq_sub_iff_add_eq.mpr (by rw [← appJ_plus,sub_add_cancel])

theorem appJ_scale (D : C(X,Square n)) (z) (B : Tuple X n m) (u : Col L m) (r : ℂ) :
    appJ D z (r • B) u = r • appJ D z B u := by
  apply ContinuousMap.ext
  intro x
  simp [combine,atX,map_smul,Finset.smul_sum]

theorem appJ_single (D : C(X,Square n)) (z) (j : Fin m) (f) (u : Col L m) :
    appJ D z (Pi.single j f) u = scaleJ D z (u j) f := by
  apply ContinuousMap.ext
  intro x
  rw [appJ_apply,combine,Finset.sum_eq_single j]
  · simp [atX]
  · intro i _ hi; simp [atX,hi]
  · simp

end

theorem appJ_poly (D : C(X,Square n)) (z) (Γ) (L : ℕ) (B : Tuple X n m) (P : Pol m) :
    appJ D z B (jets L P z) ≡ form D B P [SMOD slice D Γ z L] := by
  rw [SModEq.sub_mem]
  intro x _
  rw [ContinuousMap.sub_apply,appJ_apply,form_apply]
  exact SModEq.sub_mem.mp (combine_jets _ _ _ _)

omit [CompactSpace X] in
section

theorem scaleJ_prod (D : C(X,Square n)) (Γ) (z) (c d : Jet L) (f) :
    scaleJ D z (Trunc.prod c d) f ≡ scaleJ D z c (scaleJ D z d f) [SMOD slice D Γ z L] :=
  SModEq.sub_mem.mpr fun x _ => SModEq.sub_mem.mp (evalJet_prod _ _ _ _ (f x))

theorem appJ_times (D : C(X,Square n)) (Γ) (z) (B : Tuple X n m) (u : Col L m) (c : Jet L) :
    appJ D z B (times u c) ≡ scaleJ D z c (appJ D z B u) [SMOD slice D Γ z L] :=
  SModEq.sub_mem.mpr fun x _ => SModEq.sub_mem.mp (combine_times _ _ (atX B x) _ _)

end

section
variable {Y : Type*} [TopologicalSpace Y] {H : Y → ℂ} {A : Y → Tuple X n m}
  {U : Y → Col L m} {a : Y → Jet L} {F : Y → C(X,V n)}

theorem appJ_cont (D : C(X,Square n)) (hz : Continuous H) (hA : Continuous A) (hu : Continuous U) :
    Continuous (fun y => appJ D (H y) (A y) (U y)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact combine_cont (D.continuous.comp continuous_snd) (hz.comp continuous_fst)
    (atX_cont_both (hA.comp continuous_fst) continuous_snd) (hu.comp continuous_fst)

theorem scaleJ_cont (D : C(X,Square n)) (hz : Continuous H) (ha : Continuous a)
    (hf : Continuous F) : Continuous (fun y => scaleJ D (H y) (a y) (F y)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact evalJet_cont (D.continuous.comp continuous_snd) (hz.comp continuous_fst)
    (ha.comp continuous_fst) ((hf.comp continuous_fst).eval continuous_snd)

end


omit [CompactSpace X] in
section

theorem star_appJ (h : RealDrift ρ D) (hr : ρ) (z : ℂ) (B : Tuple X n m) (u : Col L m) :
    star (appJ D z B u) = appJ D (conj z) (star B) (star u) :=
  ContinuousMap.ext fun x => star_combine (h hr x) _ (atX B x) _

theorem star_slice (h : RealDrift ρ D) (hs : SymGraph ρ Γ) (hr : ρ)
    (hf : f ∈ slice D Γ z L) : star f ∈ slice D Γ (conj z) L := by
  intro x hx
  exact star_lost (h hr x) (hf _ (by simpa using hs hr x _ hx))

theorem appJ_congr {A : Tuple X n m} (h : ∀ j, B j ≡ A j [SMOD slice D Γ z L]) (u : Col L m) :
    appJ D z B u ≡ appJ D z A u [SMOD slice D Γ z L] := by
  rw [SModEq.sub_mem]
  intro x hx
  exact SModEq.sub_mem.mp (combine_mod (B := atX B x) (C := atX A x)
    (fun j => SModEq.sub_mem.mpr ((SModEq.sub_mem.mp (h j)) x hx)) u)

variable [NeZero L]

def lead : Col L m →ₗ[ℂ] Scalars m where
  toFun u := fun j => u j 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flat (L : ℕ) [NeZero L] : Scalars m →ₗ[ℂ] Col L m where
  toFun a := fun j => Pi.single 0 (a j)
  map_add' _ _ := by ext; simp [Pi.single_apply]; split <;> simp
  map_smul' _ _ := by ext; simp [Pi.single_apply]

@[simp] theorem lead_flat (a : Scalars m) : lead (flat L a) = a := by
  ext; simp [lead,flat]

@[simp] theorem lead_star (u : Col L m) : lead (star u) = star (lead u) := rfl

theorem lead_jet (P : Pol m) (z : ℂ) : lead (jets L P z) = fun j => (P j).eval z := by
  ext j
  change jet L _ _ 0 = _
  simp [jet_pd,pd]

theorem scaleJ_one (D : C(X,Square n)) (z : ℂ) (f) :
    scaleJ D z (Pi.single 0 1 : Jet L) f = f := by
  apply ContinuousMap.ext
  intro x
  simp [evalJet_apply,Pi.single_apply,ite_smul]

theorem appJ_flat (D : C(X,Square n)) (z : ℂ) (B : Tuple X n m) (a) :
    appJ D z B (flat L a) = mix B a := by
  apply ContinuousMap.ext
  intro x
  rw [appJ_apply,combine,mix_apply,ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [evalJet_apply,flat,atX,Pi.single_apply,ite_smul]

theorem evalJet_lead (T : Op n) (z) (u : Jet L) (a) :
    evalJet T z u a ≡ u 0 • a [SMOD lost T z 1] := by
  rw [evalJet_apply]
  have h : ∑ i : Fin L, u i • (shift T z ^ i.val) a ≡
      ∑ i : Fin L, (if i = 0 then u 0 • a else 0) [SMOD lost T z 1] := by
    apply SModEq.sum
    intro i _
    split
    · subst i; simp
    exact SModEq.zero.mpr (Submodule.smul_mem _ _
      (lost_le (T := T) (z := z) (k := i.val) (Nat.pos_of_ne_zero fun h => ‹i ≠ 0› (Fin.ext h) : 1 ≤ i.val) ⟨a,rfl⟩))
  simpa using h

theorem appJ_lead (D : C(X,Square n)) (Γ) (z) (B : Tuple X n m) (u : Col L m) :
    appJ D z B u ≡ mix B (lead u) [SMOD slice D Γ z 1] := by
  rw [SModEq.sub_mem]
  intro x _
  rw [ContinuousMap.sub_apply,appJ_apply,combine,mix_apply,ContinuousMap.sum_apply]
  apply SModEq.sub_mem.mp
  exact SModEq.sum (fun j _ => evalJet_lead _ _ (u j) (B j x))

end
end Primary
end Ensemble
