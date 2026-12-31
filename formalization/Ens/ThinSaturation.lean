module

public import Ens.RowBasis
public import Ens.Folding

/-! The saturated set is covered by countably many compact lower tests. -/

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

def ThinTest (D : C(X,Square n)) (m : ℕ) :=
  ∀ (B : Tuple X n m) (M : ℝ), 0 < M → interior (stiff D B M) = ∅ ∧
    IsConnected (stiff D B M)ᶜ

theorem thin_of_levels (hD : ∀ x, D x = (A x).map ι) (hs : maxMultiplicity ι A ≤ m)
    (hn : 0 < m)
    (hh : ∀ η : ℝ, 0 < η → interior (level ι A m η) = ∅ ∧ IsConnected (level ι A m η)ᶜ) :
    ThinTest D m := by
  intro B M hm
  obtain ⟨η,hη,h⟩ := stiff_level hD hs hn hm B
  obtain ⟨hi,hc⟩ := hh η hη
  have hd := dense_compl_of_interior_empty hi
  have hh := compl_subset_compl.mpr h
  exact ⟨eq_empty_of_subset_empty (hi ▸ interior_mono h),
    hc.subset_closure hh (fun z _ => hd z)⟩

theorem stiff_near (hn : 0 < m) (hm : 0 < M) (hz : z ∈ stiff D B M)
    {C : Tuple X n m} (hc : dist B C < (1/2)/(M*m)) {R : ℝ} (hR : 2*M ≤ R) :
    z ∈ stiff D C R := by
  intro a f i
  have h := (pi_norm_le_iff_of_nonneg (x := a)
    (mul_nonneg hm.le (norm_nonneg _))).mpr (hz a f)
  have hb : ‖mix B a + move D z f‖ ≤ ‖mix C a + move D z f‖ + m * (‖a‖ * ‖B-C‖) := by
    have he : mix B a + move D z f = mix C a + move D z f + mix (B-C) a := by
      rw [mix_sub]; abel
    exact (congrArg norm he).trans_le ((norm_add_le _ _).trans (add_le_add le_rfl (mix_bound _ _)))
  rw [dist_eq_norm] at hc
  have hsmall := mul_le_mul_of_nonneg_left ((lt_div_iff₀' (by positivity : 0 < M*m)).mp hc).le
    (norm_nonneg a)
  refine (norm_le_pi_norm _ _).trans (le_trans (b := 2*M*‖mix C a + move D z f‖) ?_
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
  linarith only [h.trans (mul_le_mul_of_nonneg_left hb hm.le),hsmall]

theorem strict_residual (h : ThinTest D m) (hn : 0 < m) (hs : Size D (graph D) m) :
    ∀ᶠ z in residual ℂ, width D (graph D) z < m := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq (Tuple X n m)
  let P (i : ℕ × ℕ) (z) := z ∉ stiff D (b i.1) (i.2+1)
  have hd : ∀ᶠ z in residual ℂ, ∀ i, P i z :=
    eventually_countable_forall.mpr fun i =>
      residual_of_dense_open (stiff_closed D (b i.1) (i.2+1)).isOpen_compl
        (dense_compl_of_interior_empty (h (b i.1) (i.2+1) (by positivity)).1)
  refine hd.mono fun z hz => lt_of_le_of_ne (hs.bound z) fun he => ?_
  obtain ⟨B,M,hM,hz'⟩ := exists_stiff (hs.rows z) he
  obtain ⟨i,hi⟩ := hb.exists_dist_lt B (by positivity : 0 < (1/2)/(M*(m:ℝ)))
  obtain ⟨j,hj⟩ := exists_nat_ge (2*M)
  exact hz (i,j) (stiff_near hn hM hz' hi (hj.trans (le_add_of_nonneg_right zero_le_one)))

end Primary
end Ensemble
