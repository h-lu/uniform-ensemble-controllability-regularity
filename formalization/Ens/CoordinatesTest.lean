module

public import Ens.Stiff

/-! Coordinate extraction implies saturation and a single positive Lipschitz level. -/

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

scoped instance rowGroup (D : C(X,Square n)) (Γ) (z) : AddCommGroup (rowAt D Γ z) :=
  Submodule.addCommGroup (R := ℂ) (M := ProfileDual X n) _

def inspectRow (D : C(X,Square n)) (Γ) (z) (B : Tuple X n m) :
    rowAt D Γ z →ₗ[ℂ] Scalars m :=
  (testInput (ofColumns B)).comp (rowAt D Γ z).subtype

theorem inspect_apply (D : C(X,Square n)) (Γ) (z) (B : Tuple X n m) (p : rowAt D Γ z) (i) :
    inspectRow D Γ z B p i = p.val (B i) := by simp [inspectRow,testInput,column_ofColumns]

theorem reads_iso (hs : Size D Γ m) (r : Fin m → rowAt D Γ z)
    (hr : ∀ j i, (r j).val (B i) = if j = i then 1 else 0) :
    width D Γ z = m ∧ ∀ p : rowAt D Γ z, p = ∑ i, p.val (B i) • r i := by
  let := hs.rows z
  have he (a : Scalars m) : inspectRow D Γ z B (∑ i, a i • r i) = a := by
    funext i
    rw [map_sum,Finset.sum_apply]
    simp [inspect_apply,hr]
  have hsur : Function.Surjective (inspectRow D Γ z B) := fun a => ⟨_,he a⟩
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsur
  rw [finrank_pi,Fintype.card_fin] at hdim
  have hd := (hs.bound z).antisymm hdim
  refine ⟨hd,fun p => ?_⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℂ (rowAt D Γ z) = finrank ℂ (Scalars m) from by
      rw [finrank_pi,Fintype.card_fin]; exact hd)).mpr hsur
  apply hinj
  rw [he (fun i => p.val (B i))]
  exact funext (inspect_apply _ _ _ _ _)

theorem expansion_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : Fin m → E}
    {a : Scalars m} {ℓ : E} (hm : 0 < M) (hr : ∀ i, ‖r i‖ ≤ M)
    (hu : ‖ℓ‖ = 1) (hv : ℓ = ∑ i, a i • r i)
    (hn : ∀ i, ‖a i‖ < 1/((m+1:ℝ)*M)) : False := by
  have ht : 0 < (m+1:ℝ)*M := by positivity
  have h : ‖ℓ‖ ≤ m * (1/((m+1:ℝ)*M)*M) := by
    calc
      _ = ‖∑ i, a i • r i‖ := congrArg norm hv
      _ ≤ ∑ i, ‖a i • r i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, 1/((m+1:ℝ)*M)*M := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul (hn i).le (hr i) (norm_nonneg (r i)) (by positivity)
      _ = _ := by simp
  rw [hu,div_mul_eq_mul_div,one_mul,← mul_div_assoc] at h
  exact (not_le.mpr (show (m : ℝ)*M < 1 * ((m+1:ℝ)*M) by linarith))
    ((le_div_iff₀ ht).mp h)

theorem stiff_expansion (hD : ∀ x, D x = (A x).map ι) (hs : maxMultiplicity ι A ≤ m)
    (hm : 0 < M) (hz : z ∈ stiff D B M) :
    multiplicity ι A z = m ∧ ∀ ℓ ∈ leftRows ι A z, ‖ℓ‖ = 1 →
      ∃ i, 1/((m+1:ℝ)*M) ≤ ‖ℓ (B i)‖ := by
  choose r hr he using (stiff_iff hm.le).mp hz
  let p (j : Fin m) : rowAt D (graph D) z :=
    ⟨r j,left_le_rows hD (eigen_mem_leftRows hD (he j).1 (finite_bound hs z))⟩
  obtain ⟨hd,hi⟩ := reads_iso (B := B) (size_graph hD hs) p (fun j => (he j).2)
  refine ⟨by rw [← width_graph hD (finite_bound hs z),hd],?_⟩
  intro ℓ hl hu
  by_contra! hn
  have hq := hi ⟨ℓ,left_le_rows hD hl⟩
  have hv : ℓ = ∑ i, ℓ (B i) • r i := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val hq
  exact expansion_test (a := fun i => ℓ (B i)) (E := ProfileDual X n) hm hr hu hv hn

theorem stiff_level (hD : ∀ x, D x = (A x).map ι) (hs : maxMultiplicity ι A ≤ m)
    (hn : 0 < m) (hm : 0 < M) (B : Tuple X n m) :
    ∃ η > 0, stiff D B M ⊆ level ι A m η := by
  obtain ⟨η,hη,h⟩ := bl_of_test (B := B) (t := 1/((m+1:ℝ)*M)) hD
    (finite_bound hs) (stiff_compact D B hn hm.le) (by positivity)
      (fun _ hz => (stiff_expansion hD hs hm hz).2)
  refine ⟨η,hη,fun z hz => ?_⟩
  have he := (stiff_expansion hD hs hm hz).1
  exact ⟨spectral_of_multiplicity_pos ι A (by rw [he]; positivity),he,h z hz⟩

end Primary
end Ensemble
