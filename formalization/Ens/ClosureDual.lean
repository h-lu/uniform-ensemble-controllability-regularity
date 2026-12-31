module

public import Ens.Evaluation

/-! Separating an individual target from a closed linear subspace. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem closure_of_dual (S : Submodule ℂ E) {x : E}
    (h : ∀ L : E →L[ℂ] ℂ, (∀ f ∈ S, L f = 0) → L x = 0) : x ∈ S.topologicalClosure := by
  let T := S.topologicalClosure
  have ht : IsClosed (T : Set E) := S.isClosed_topologicalClosure
  by_contra hx
  have hn : T.mkQL x ≠ 0 := fun he => hx ((Submodule.Quotient.mk_eq_zero T).mp he)
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ (T.mkQL x) ((norm_ne_zero_iff (a := T.mkQL x)).mpr hn)
  have hzero := h (g.comp T.mkQL) fun f hf => by
    have hf' : T.mkQL f = 0 := (Submodule.Quotient.mk_eq_zero T).mpr (S.le_topologicalClosure hf)
    rw [ContinuousLinearMap.comp_apply, hf', map_zero]
  have hgz : g (T.mkQL x) = 0 := hzero
  rw [hgz] at hg
  exact hn (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hg.symm))

theorem submodule_dense_of_dual (S : Submodule ℂ E)
    (h : ∀ L : E →L[ℂ] ℂ, (∀ f ∈ S, L f = 0) → L = 0) : S.topologicalClosure = ⊤ :=
  top_unique fun x _ => closure_of_dual S fun L hl => DFunLike.congr_fun (h L hl) x

theorem approx_sum_of_dual {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (G : ι → V →ₗ[ℂ] E) {x : E}
    (h : ∀ L : E →L[ℂ] ℂ, (∀ i p, L (G i p) = 0) → L x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ι → V, ‖(∑ i, G i (P i)) - x‖ < ε := by
  classical
  let A : (ι → V) →ₗ[ℂ] E :=
    { toFun := fun P => ∑ i, G i (P i)
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum] }
  have hx : x ∈ A.range.topologicalClosure := by
    refine closure_of_dual A.range fun L hl => h L fun i p => hl _ ⟨Pi.single i p,?_⟩
    change (∑ j, G j ((Pi.single i p : ι → V) j)) = G i p
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,map_zero]
    · simp
  obtain ⟨_,⟨P,rfl⟩,he⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (A.range : Set E) from hx) ε hε
  rw [dist_comm,dist_eq_norm] at he
  exact ⟨P,he⟩

end Ensemble

