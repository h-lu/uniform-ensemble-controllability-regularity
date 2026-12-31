module

public import Ens.JetAction

/-! Generation in each primary module by successive lifting of the ordinary rank test. -/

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

omit [CompactSpace X] in
theorem prescribe (s : Finset X) (b : X → V n) : ∃ f : C(X,V n), ∀ x ∈ s, f x = b x := by
  choose f hf hh using fun x : s => supported_at s x (b x)
  refine ⟨∑ x : s, f x,fun x hx => ?_⟩
  rw [ContinuousMap.sum_apply,Finset.sum_eq_single (⟨x,hx⟩ : s)]
  · exact hf _
  · intro y _ hy
    exact hh y _ (Ne.symm hy)
  · simp

theorem take_preimage (hf : f ∈ slice D Γ z 1) (h : {x | (x,z) ∈ Γ}.Finite) :
    ∃ g : C(X,V n), ∀ x, (x,z) ∈ Γ → move D z g x = f x := by
  choose! b hb using fun x hx => (show ∃ b, (shift (op (D x)) z ^ 1) b = f x from hf x hx)
  obtain ⟨g,hg⟩ := prescribe h.toFinset b
  refine ⟨g,fun x hx => ?_⟩
  rw [move_apply,hg x (h.mem_toFinset.mpr hx)]
  simpa using hb x hx

def raise (z : ℂ) : Col L m →ₗ[ℂ] Col L m where
  toFun u := times u (jet L (Polynomial.X - C z) z)
  map_add' _ _ := times_add _ _ _
  map_smul' _ _ := times_smul _ _ _

theorem scaleJ_shift (D : C(X,Square n)) (Γ) (L : ℕ) (z) (f) :
    scaleJ D z (jet L (Polynomial.X-C z) z) f ≡ move D z f [SMOD slice D Γ z L] := by
  rw [SModEq.sub_mem]
  intro x _
  rw [ContinuousMap.sub_apply,scaleJ_apply,move_apply,shift_eval]
  exact SModEq.sub_mem.mp (evalJet_jet _ _ _ _ _)

theorem appJ_raise (D : C(X,Square n)) (Γ) (z) (B : Tuple X n m) (u : Col L m) :
    appJ D z B (raise z u) ≡ move D z (appJ D z B u) [SMOD slice D Γ z L] :=
  (appJ_times _ _ _ _ _ _).trans (scaleJ_shift _ _ _ _ _)

omit [CompactSpace X] in
theorem slice_mono (h : k ≤ L) : slice D Γ z L ≤ slice D Γ z k :=
  fun _ ht x hx => lost_le h (ht x hx)

theorem raise_step (he : ∀ x, (x,z) ∈ Γ → move D z g x = f x)
    (h : g - appJ D z B u ∈ slice D Γ z k) (hk : k+1 ≤ L) :
    f - appJ D z B (raise z u) ∈ slice D Γ z (k+1) := by
  rw [← SModEq.sub_mem]
  have e := appJ_raise D Γ z B u
  refine SModEq.trans (y := move D z (appJ D z B u)) ?_
    (SModEq.sub_mem.mpr (slice_mono hk (SModEq.sub_mem.mp e.symm)))
  rw [SModEq.sub_mem]
  intro x hx
  obtain ⟨a,ha⟩ := h x hx
  rw [ContinuousMap.sub_apply,← he x hx,← ContinuousMap.sub_apply,← map_sub,move_apply,← ha]
  exact ⟨a,by rw [pow_succ',mul_apply_eq_comp]⟩

omit [CompactSpace X] in
theorem lead_raise [NeZero L] (z) (u : Col L m) : lead (raise z u) = 0 := by
  choose P hp using fun i => jet_surj z (u i)
  have e : jets L P z = u := funext hp
  rw [← e]
  change lead (times _ _) = _
  rw [← jets_mulCol,lead_jet]
  ext
  simp [mulCol]

variable [NeZero L]

theorem RankAt.jets_to (hr : RankAt D Γ z B) (hs : Size D Γ m)
    (hk : k ≤ L) (f : C(X,V n)) : ∃ u : Col L m, f - appJ D z B u ∈ slice D Γ z k := by
  induction k generalizing f with
  | zero => exact ⟨0,fun x _ => ⟨f x,by simp⟩⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := hr.mod_one (hs.rows z) f
    obtain ⟨g,hg⟩ := take_preimage ha (hs.samples z)
    obtain ⟨u,hu⟩ := ih (Nat.le_of_succ_le hk) g
    refine ⟨flat L a + raise z u,?_⟩
    rw [map_add,appJ_flat,← sub_sub]
    exact raise_step hg hu hk

theorem RankAt.jets_onto (hr : RankAt D Γ z B) (hs : Size D Γ m) (f : C(X,V n)) :
    ∃ u : Col L m, appJ D z B u ≡ f [SMOD slice D Γ z L] := by
  obtain ⟨u,hu⟩ := hr.jets_to hs (le_refl L) f
  exact ⟨u,(SModEq.sub_mem.mpr hu).symm⟩

theorem RankAt.higher (hr : RankAt D Γ z B) (hs : Size D Γ m) (hf : f ∈ slice D Γ z 1) :
    ∃ u : Col L m, f - appJ D z B (raise z u) ∈ slice D Γ z L := by
  obtain ⟨g,hg⟩ := take_preimage hf (hs.samples z)
  obtain ⟨u,hu⟩ := hr.jets_to hs (Nat.sub_le L 1) g
  have he : L - 1 + 1 = L := Nat.sub_add_cancel (NeZero.pos L)
  exact ⟨u,by simpa only [he] using raise_step hg hu he.le⟩


theorem RankAt.relation (hr : RankAt D Γ z B) (hs : Size D Γ m) {a : Scalars m}
    (ha : mix B a ∈ slice D Γ z 1) :
    ∃ u : Col L m, lead u = a ∧ appJ D z B u ∈ slice D Γ z L := by
  obtain ⟨u,hu⟩ := hr.higher (L := L) hs ha
  exact ⟨flat L a - raise z u,by rw [map_sub,lead_flat,lead_raise,sub_zero],
    by rwa [map_sub,appJ_flat]⟩

omit [NeZero L] [CompactSpace X] in
theorem pre_near {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Submodule ℂ F)
    (T : E →ₗ[ℂ] F) (f : F) (ε) : Convex ℝ {u | Near U (T u - f) ε} := by
  intro a ha b hb x y hx hy he
  change Near U (T _ - f) ε
  have e : T (x • a + y • b) - f = x • (T a - f) + y • (T b - f) := by
    rw [map_add,T.map_smul_of_tower,T.map_smul_of_tower,smul_sub,smul_sub,← add_sub_add_comm,
      ← add_smul,he,one_smul]
  rw [e]
  exact convex_near U ε ha hb hx hy he

omit [NeZero L] in
theorem slice_open (D : C(X,Square n)) (hk : IsCompact Γ) (L : ℕ)
    {F : ℂ → C(X,V n)} (hF : Continuous F) (he : 0 < ε) :
    IsOpen {z | Near (slice D Γ z L) (F z) ε} := by
  simp only [near_slice hk he]
  convert over_open hk continuous_snd (near_open (D.continuous.comp continuous_fst)
    continuous_snd ((hF.comp continuous_snd).eval continuous_fst) L ε) using 1
  ext z
  simp
  grind

theorem jet_approx (hs : Size D Γ m) (hk : IsCompact Γ) (hr : ∀ z, RankAt D Γ z B)
    (f : C(X,V n)) (he : 0 < ε) :
    ∃ G : C(ℂ,Col L m), ∀ z, Near (slice D Γ z L) (appJ D z B (G z) - f) ε := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (fun z => pre_near (slice D Γ z L) (appJ D z B) f ε) ?_
  intro z
  obtain ⟨u,hu⟩ := (hr z).jets_onto (L := L) hs f
  exact ⟨u,(slice_open D hk L
    ((appJ_cont D continuous_id (continuous_const (y := B))
      (continuous_const (y := u))).sub (continuous_const (y := f))) he).mem_nhds
    (near_of_mem (SModEq.sub_mem.mp hu) he)⟩

end Primary
end Ensemble
