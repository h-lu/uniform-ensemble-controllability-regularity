module

public import Ens.CapRequest

/-! Eliminating an open cap from the obstruction using one exterior pole. -/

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

variable {a₀ γ : ℂ} {δ : ℝ}

variable {v₁ : Dir ρ Z 1 m}

theorem scalar_cut (hk : IsClosed K) (hc : IsCompact M) (ha : a₀ ∉ M)
    (hs : ∀ z ∈ K, (invert a₀ γ z).im ≤ 1)
    {q : Polynomial ℂ} (h : ∀ z ∈ M, (invert a₀ γ z).im ≤ 3/2 → ‖jet L q (invert a₀ γ z)‖ < ε)
    (he : 0 < ε) :
    ∃ c : C(ℂ,Jet L), EqOn c 0 K ∧ ∀ z ∈ M, ‖c z - jet L q (invert a₀ γ z)‖ < ε := by
  let U := {z ∈ M | 3/2 ≤ (invert a₀ γ z).im}
  have hi := inv_cont ha γ
  have hu : IsClosed U := hc.isClosed.isClosed_le continuousOn_const
    (Complex.continuous_im.comp_continuousOn hi)
  have hd : Disjoint K U := disjoint_left.mpr fun z hz h =>
    (show (1:ℝ) < 3/2 by norm_num).not_ge (le_trans h.2 (hs z hz))
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed hk hu hd
  have : TietzeExtension.{0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let f : C(M,Jet L) := ⟨_,((jet_cont L q).comp_continuousOn hi).domRestrict⟩
  obtain ⟨g,hg⟩ := f.exists_extension hc.isClosed.isClosedEmbedding_subtypeVal
  refine ⟨⟨fun z => χ z • g z,χ.continuous.smul g.continuous⟩,fun z hz => ?_,fun z hz => ?_⟩
  · simp [h0 hz]
  have heq : g z = jet L q (invert a₀ γ z) := DFunLike.congr_fun hg ⟨z,hz⟩
  change ‖χ z • g z - _‖ < ε
  rw [heq]
  rcases le_total (3/2) (invert a₀ γ z).im with h'|h'
  · simpa only [h1 (show z ∈ U from ⟨hz,h'⟩),Pi.one_apply,one_smul,sub_self,norm_zero] using! he
  · rw [show ∀ v : Jet L, χ z • v - v = (χ z - 1) • v by intro v; rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.mpr ⟨by linarith [(hχ z).1],by linarith [(hχ z).2]⟩)).trans_lt (h z hz h')

theorem times_one_le (u : Col 1 m) (a : Jet 1) : ‖times u a‖ ≤ ‖u‖ * ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  fin_cases k
  have he (v : Jet 1) : prod v a 0 = v 0 * a 0 := by
    simp [prod,atCoeff]
  change ‖prod (u j) a 0‖ ≤ _
  rw [he,norm_mul]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))
    (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

variable [CompactSpace Z]

theorem cap_implies {H : C(Z,Col 1 m)} (hk : IsClosed K)
    (hs : ∀ z ∈ K, (invert a₀ γ z).im ≤ 1)
    [CompactSpace (obstruction K v₁)] (ha : a₀ ∈ exterior (obstruction K v₁))
    (hd : obstruction K v₁ ⊆ safePart Z a₀ δ)
    (h : ∀ ε > 0, CapRequest a₀ γ δ v₁ H ε) : CanApprox K v₁ H := by
  refine on_obstruction fun ε he => ?_
  let η := ε / (‖v₁.val‖+3)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨A,q,hA,hq⟩ := h η hη
  obtain ⟨R,hR⟩ := pole_columns ha γ A hη
  have hc : IsCompact (obstruction K v₁) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨c,hc',hec⟩ := scalar_cut (L := 1) (q := q) hk hc (exterior_sub _ ha) hs
    (fun z hz => hq ⟨z,(hd hz).1⟩ (hd hz).2) hη
  refine ⟨R,c,hc',fun z hz => ?_⟩
  let u := invert a₀ γ z
  have ht : dist (times (v₁.val z) (c z)) (times (v₁.val z) (jet 1 q u)) ≤ ‖v₁.val‖ * η := by
    rw [dist_eq_norm,← times_sub]
    exact (times_one_le _ _).trans (mul_le_mul (v₁.val.norm_coe_le_norm z)
      (hec z hz).le (norm_nonneg _) (norm_nonneg _))
  have hb := (dist_triangle (mixMap v₁ R c z) (mix (v₁.val z) A (jet 1 q) u) (H z))
  have h1 : dist (mixMap v₁ R c z) (mix (v₁.val z) A (jet 1 q) u) ≤ η + ‖v₁.val‖ * η :=
    (dist_add_add_le _ _ _ _).trans (add_le_add (hR z hz).le ht)
  have h2 : dist (mix (v₁.val z) A (jet 1 q) u) (H z) < η := hA z (hd hz).2
  have h3 : η * (‖v₁.val‖+3) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem remove_cap (hk : IsClosed K) (hs : ∀ z ∈ K, (invert a₀ γ z).im ≤ 1)
    [CompactSpace (obstruction K v₁)] (ha : a₀ ∈ exterior (obstruction K v₁))
    (hd : obstruction K v₁ ⊆ safePart Z a₀ δ)
    (h : ∀ H ∈ CapData Z 1 m a₀ γ δ, ∀ ε > 0, CapRequest a₀ γ δ v₁ H ε) :
    Disjoint (cap a₀ γ 2) (obstruction K v₁) := by
  apply obs_outside (cap_open a₀ γ (by norm_num : (0:ℝ) ≤ 2))
  intro H hH
  exact cap_implies hk hs ha hd (h H fun z _ hz => hH z (not_lt_of_ge hz))

end Trunc
end Ensemble

