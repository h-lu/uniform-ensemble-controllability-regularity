module

public import Ens.Spread

/-! Lifting changes of full-rank matrices and working in a chart of the prescribed relation. -/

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

variable [CompactSpace Y]

theorem ColumnsBasis.perturb (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)
    (h : Room K k m d) (ht : Fits Y d) (hs : IsClosed S)
    {A : Y → Tuple X n m} (hc : Continuous A) (hA : ∀ t, Fixed ρ _ (A t))
    (hr : ∀ t ∈ S, R.matrix J (A t) ∈ full K k m) (he : 0 < ε) :
    ∃ G : C(Y,Tuple X n m), (∀ t ∈ S, G t = 0) ∧
      ∀ t, Fixed ρ _ (G t) ∧ ‖G t‖ < ε ∧ R.matrix J (A t + G t) ∈ full K k m := by
  have hn : ∀ᶠ a : Rect K k m in 𝓝 0, ‖R.put J a‖ < ε :=
    (R.put_cont J).continuousAt.norm.eventually (gt_mem_nhds (by simpa))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp hn
  let f : C(Y,Rect K k m) := ⟨_,(R.matrix_cont J).comp hc⟩
  obtain ⟨g,hg,hg'⟩ := (full_moves h ht).relative full_open hs.isCompact f
    (fun t ht => hr t ht) hδ
  let G : C(Y,Tuple X n m) := ⟨fun t => R.put J (g t - f t),
    (R.put_cont J).comp (g.continuous.sub f.continuous)⟩
  refine ⟨G,fun t ht => by simp [G,hg ht],fun t => ⟨R.put_fixed J _,hsmall
    (mem_ball_zero_iff.mpr (by rw [← dist_eq_norm]; exact (hg' t).2)),?_⟩⟩
  change R.matrix J (A t + R.put J (g t - R.matrix J (A t))) ∈ _
  rw [R.read_add J (hA t),add_sub_cancel]
  exact (hg' t).1

omit [CompactSpace X] in
theorem matrix_of_subset (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ)
    {B : Tuple X n m} {P : Tuple X n r} {e : Fin r → Fin m} (h : ∀ j, B (e j) = P j)
    (hp : R.matrix J P ∈ full K k r) : R.matrix J B ∈ full K k m := by
  apply LinearIndependent.of_comp (LinearMap.funLeft K K e)
  have he : (LinearMap.funLeft K K e) ∘ (R.matrix J B) = R.matrix J P := by
    funext i j
    change J.back (R.q (B (e j)) i) = _
    rw [h]
    rfl
  rw [he]
  exact hp

variable {j₀ : Fin (m+1)} {U₀ : Y → Col L (m+1)}

def insertZero (i : Fin (m+1)) (A : Tuple X n m) : Tuple X n (m+1) :=
  i.insertNth 0 A

omit [CompactSpace X] in
theorem insertZero_cont (i : Fin (m+1)) :
    Continuous (insertZero (X := X) (n := n) i) := by
  apply continuous_pi
  intro j
  cases j using Fin.succAboveCases i with
  | _ => simp only [insertZero,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]; fun_prop

theorem insertZero_small (i : Fin (m+1)) (h : ‖B‖ < ε) : ‖insertZero i B‖ < ε := by
  have hp := (norm_nonneg _).trans_lt h
  apply (pi_norm_lt_iff hp).mpr
  intro j
  cases j using Fin.succAboveCases i with
  | x => simpa [insertZero] using hp
  | p j => simpa [insertZero] using (pi_norm_lt_iff hp).mp h j

variable [NeZero L]

theorem change_chart (h : Setting D Γ ρ L (m+1)) (hz : Fixed ρ _ z)
    (R : ColumnsBasis D Γ ρ z k) (J : Ground K ρ) (hR : Room K k m d)
    (hu : Continuous U₀) (hs : ∀ t ∈ S, Fixed ρ _ (U₀ t))
    (hw : IsCompact W) (hw' : Fits W d) (hi : ∀ t ∈ W, lead (U₀ t) j₀ ≠ 0)
    {A : Y → Tuple X n (m+1)} (hc : Continuous A) (hA : ∀ t, Fixed ρ _ (A t))
    (he : 0 < ε) :
    ∃ G : C(Y,Tuple X n (m+1)), (∀ t, Fixed ρ _ (G t) ∧ ‖G t‖ < ε) ∧
      (∀ t ∈ S, appJ D z (G t) (U₀ t) ∈ slice D Γ z L) ∧
      ∀ t ∈ W, R.matrix J (A t + G t) ∈ full K k (m+1) := by
  let := isCompact_iff_compactSpace.mp hw
  obtain ⟨δ,hδ,hg⟩ := spread_changes D Γ z he hw hu hi
  let C (t : W) := fun j => A t.val (j₀.succAbove j)
  have hC : Continuous C := continuous_pi fun _ =>
    (continuous_apply _).comp (hc.comp continuous_subtype_val)
  obtain ⟨v,_,hv⟩ := R.perturb J hR hw' isClosed_empty hC
    (fun t hr => funext fun j => congrFun (hA t hr) (j₀.succAbove j))
    (fun _ hn => hn.elim) hδ
  obtain ⟨b,_,hb⟩ := extend_closed (IsClosedEmbedding.subtypeVal hw.isClosed)
    ⟨_,(insertZero_cont j₀).comp v.continuous⟩ univ_nonempty isClosed_univ convex_univ
    (fun _ => mem_univ _)
  have hb' (t : W) : b t.val = insertZero j₀ (v t) := hb t
  obtain ⟨g,hg,hg'⟩ := hg b (fun t ht => by
    rw [show b t = _ from hb' ⟨t,ht⟩]; exact insertZero_small _ (hv _).2.1)
  refine ⟨⟨fun t => symmPart ρ (g t),(symm_cont ρ).comp g.continuous⟩,
    fun t => ⟨symmPart_fixed _ _,(symmPart_norm _ _).trans_lt (hg t).1⟩,
    fun t ht => symm_relation h hz (hs t ht) (hg t).2,fun t ht => ?_⟩
  let s : W := ⟨t,ht⟩
  apply matrix_of_subset R J (e := j₀.succAbove) _ (hv s).2.2
  intro j
  change A t _ + symmPart ρ (g t) (j₀.succAbove j) = A t _ + v s j
  rw [symm_tuple_apply,hg' _ ht _ (Fin.succAbove_ne _ _),show b t = _ from hb' s,
    insertZero,Fin.insertNth_apply_succAbove]
  exact congrArg (_ + ·) (symm_fix (a := v s j) (ρ := ρ)
    fun h => congrFun ((hv s).1 h) j)

end Primary
end Ensemble

