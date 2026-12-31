module

public import Ens.GenericTools

/-! Baire avoidance of saturated values by affine motion of the roots. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X] (D : C(X, Mat ℂ n n)) (B : C(X, Mat ℂ n m))

def fullSet (N : ℕ) : Set ℂ := ⋂ j, evalSet D B j N

def fullEvaluation (z : ℂ) := ∀ j, ∃ ℓ, Extracts D B j z ℓ

theorem fullSet_closed (N : ℕ) : IsClosed (fullSet D B N) :=
  isClosed_iInter fun _ => evalSet_closed _ _ _ _

theorem fullSet_subset (N : ℕ) {z : ℂ} (h : z ∈ fullSet D B N) :
    fullEvaluation D B z := by
  intro j
  obtain ⟨ℓ,_,he⟩ := (evalSet_iff D B j (Nat.cast_nonneg N) z).mp (mem_iInter.mp h j)
  exact ⟨ℓ,he⟩

theorem fullSet_cover {z : ℂ} (h : fullEvaluation D B z) :
    ∃ N, z ∈ fullSet D B N := by
  choose l hl using h
  obtain ⟨M,hM⟩ := (Set.finite_range fun j => ‖l j‖).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_ge M
  refine ⟨N, mem_iInter.mpr fun j => ?_⟩
  exact (evalSet_iff _ _ j (Nat.cast_nonneg N) z).mpr
    ⟨l j, (hM (mem_range_self j)).trans hN,hl j⟩

theorem fullSet_dense_compl (hc : Controllable D B) (j : Fin m) (N : ℕ) :
    Dense (fullSet D B N)ᶜ :=
  (dense_compl_of_interior_empty (evalSet_no_interior hc j (Nat.cast_nonneg N))).mono
    (compl_subset_compl.mpr (iInter_subset _ j))

theorem fullSet_dense_real {A : C(X, Mat ℝ n n)}
    (hD : ∀ x, D x = (A x).map Complex.ofRealHom)
    (hc : Controllable D B) (j : Fin m) (hn : NoRealInterval Complex.ofRealHom A m) (N : ℕ) :
    Dense (Complex.ofReal ⁻¹' (fullSet D B N)ᶜ) := by
  rw [preimage_compl]
  apply dense_compl_of_interior_empty
  by_contra he
  obtain ⟨a,b,hab,hsub⟩ := has_interval (nonempty_iff_ne_empty.mpr he)
  apply hn
  refine ⟨a,b,hab, fun t ht => ?_⟩
  have he' := saturated_of_extracts _ _ hD hc (fullSet_subset _ _ N (hsub ht))
  refine ⟨spectral_of_multiplicity_pos _ _ ?_,he'⟩
  rw [he']
  exact_mod_cast Fin.pos j

def rootMotion (ι : K →+* ℂ) (z : ℂ) (p : K × K) := ι p.1 + ι p.2 * z

def MovesRoots (ι : K →+* ℂ) :=
  ∀ (z : ℂ) (N : ℕ), Dense (rootMotion ι z ⁻¹' (fullSet D B N)ᶜ)

theorem movesRoots_complex (hc : Controllable D B) (j : Fin m) :
    MovesRoots D B (RingHom.id ℂ) :=
  fun z N => (fullSet_dense_compl _ _ hc j N).preimage (isOpenMap_affine z)

theorem movesRoots_real {A : C(X,Mat ℝ n n)}
    (hD : ∀ x, D x = (A x).map Complex.ofRealHom)
    (hc : Controllable D B) (j : Fin m) (hn : NoRealInterval Complex.ofRealHom A m) :
    MovesRoots D B Complex.ofRealHom := by
  intro z N
  by_cases hz : z.im = 0
  · have he : rootMotion Complex.ofRealHom z =
        Complex.ofReal ∘ fun p : ℝ × ℝ => p.1 + p.2 * z.re := by
      funext p
      have hh : (z.re:ℂ) = z := Complex.ext rfl (by simp [hz])
      simp only [rootMotion, Function.comp_apply, Complex.ofReal_add, Complex.ofReal_mul, hh]
      rfl
    rw [he]
    exact (fullSet_dense_real D B hD hc j hn N).preimage (isOpenMap_affine z.re)
  · exact (fullSet_dense_compl D B hc j N).preimage (isOpenMap_real_affine hz)

theorem root_motion_dense {ι : K →+* ℂ} (hι : Continuous ι)
    (hm : MovesRoots D B ι) (Z : Finset ℂ) :
    Dense {p : K × K | ∀ z ∈ Z, ¬ fullEvaluation D B (rootMotion ι z p)} := by
  let P := fun i : Z × ℕ => fun p => rootMotion ι i.1 p ∈ (fullSet D B i.2)ᶜ
  have ho (i) : IsOpen {p | P i p} :=
    (fullSet_closed _ _ i.2).isOpen_compl.preimage
      ((hι.comp continuous_fst).add ((hι.comp continuous_snd).mul continuous_const))
  apply (dense_all ho (fun i => hm i.1 i.2)).mono
  intro p hp z hz he
  obtain ⟨N,hN⟩ := fullSet_cover D B he
  exact hp (⟨z,hz⟩,N) hN

end Ensemble

