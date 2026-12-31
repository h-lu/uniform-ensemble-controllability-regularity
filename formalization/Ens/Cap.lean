module

public import Ens.Resolvent

/-! Inversion charts and perturbations confined to a cap. -/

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

def back (a₀ γ w : ℂ) := a₀ - γ * w⁻¹

def cap (a₀ γ : ℂ) (r : ℝ) := {z | r < (invert a₀ γ z).im}

theorem inv_cont {D : Set ℂ} (h : a₀ ∉ D) (γ : ℂ) : ContinuousOn (invert a₀ γ) D := by
  exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun z hz =>
    sub_ne_zero.mpr (fun e => h ((show z = a₀ from e.symm) ▸ hz)))

theorem inv_at (hz : a₀ ≠ z) (γ : ℂ) : ContinuousAt (invert a₀ γ) z :=
  continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr hz))

theorem back_inv (hg : γ ≠ 0) (a₀ z) : back a₀ γ (invert a₀ γ z) = z := by
  unfold back invert
  rw [mul_inv_rev,inv_inv,← mul_assoc,mul_right_comm,mul_inv_cancel₀ hg,one_mul,sub_sub_cancel]

theorem back_on (h : a₀ ∉ D) (hg : γ ≠ 0) :
    ContinuousOn (back a₀ γ) (invert a₀ γ '' D) := by
  refine continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.inv₀ ?_))
  rintro _ ⟨z,hz,rfl⟩
  exact mul_ne_zero hg (inv_ne_zero (sub_ne_zero.mpr (fun e => h ((show z = a₀ from e.symm) ▸ hz))))

theorem pole_not_in (a₀ γ) (hr : 0 ≤ r) : a₀ ∉ cap a₀ γ r := by
  simp only [cap,invert,sub_self,inv_zero,mul_zero,Complex.zero_im,mem_ofPred_eq,not_lt]
  exact hr

theorem cap_open (a₀ γ) (hr : 0 ≤ r) : IsOpen (cap a₀ γ r) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have ha : a₀ ≠ z := fun e => pole_not_in a₀ γ hr (e.symm ▸ hz)
  exact (Complex.continuous_im.continuousAt.comp (inv_at ha γ)).eventually
    (lt_mem_nhds (show r < (invert a₀ γ z).im from hz))

theorem cap_bound (hz : 1 ≤ (invert a₀ γ z).im) : dist z a₀ ≤ ‖γ‖ := by
  have hn : a₀ ≠ z := by
    rintro rfl
    simp [invert] at hz; linarith
  have he := hz.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [invert,norm_mul,norm_inv,← div_eq_mul_inv,le_div_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),one_mul,← dist_eq_norm,dist_comm] at he
  exact he

theorem cap_disjoint (ha : ‖γ‖ < |a₀.im|) (hz : 1 ≤ (invert a₀ γ z).im) :
    (invert a₀ γ (conj z)).im < 1 := by
  by_contra! h
  have h1 := cap_bound hz
  have h2 := cap_bound h
  rw [dist_eq_norm] at h1 h2
  have h3 := (Complex.abs_im_le_norm _).trans h1
  have h4 := (Complex.abs_im_le_norm _).trans h2
  rw [Complex.sub_im,Complex.conj_im,abs_le] at h4
  rw [Complex.sub_im,abs_le] at h3
  rw [lt_abs] at ha
  rcases ha with h|h <;> linarith [h3.1,h3.2,h4.1,h4.2]

def safePart (Z : Set ℂ) (a₀ : ℂ) (δ : ℝ) := {z ∈ Z | δ ≤ dist z a₀}

theorem safe_compact (hk : IsCompact Z) (a₀ δ) : IsCompact (safePart Z a₀ δ) :=
  hk.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem pole_out (hd : 0 < δ) (Z a₀) : a₀ ∉ safePart Z a₀ δ := by
  simp [safePart,hd.not_ge]

theorem change_local (hk : IsCompact D) (ha : a₀ ∉ D)
    {f : ℂ → Col L m} (hf : ContinuousOn f D)
    (he : 0 < ε) (h : ∀ z ∈ D, ‖f z‖ < ε) (γ : ℂ) :
    ∃ g : ℂ → Col L m, Continuous g ∧ (∀ z, ‖g z‖ < ε) ∧
      (∀ z, (invert a₀ γ z).im ≤ 1 → g z = 0) ∧
      ∀ z ∈ D, 3/2 < (invert a₀ γ z).im → g z = f z := by
  obtain ⟨u,hu,hu'⟩ := extend_on hk.isClosed hf
  let B := {z ∈ D | 3/2 ≤ (invert a₀ γ z).im}
  let U := cap a₀ γ 1 ∩ {z | ‖u z‖ < ε}
  have hb : IsClosed B :=
    hk.isClosed.isClosed_le continuousOn_const (Complex.continuous_im.comp_continuousOn (inv_cont ha γ))
  have ho : IsOpen U := (cap_open _ _ zero_le_one).inter (isOpen_lt hu.norm continuous_const)
  have hs : B ⊆ U := fun z hz => ⟨lt_of_lt_of_le (by norm_num : (1:ℝ) < 3/2) hz.2,
    by change ‖u z‖ < ε; rw [hu' hz.1]; exact h _ hz.1⟩
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl hb
    (disjoint_compl_left_iff_subset.mpr hs)
  refine ⟨fun z => χ z • u z,χ.continuous.smul hu,fun z => ?_,fun z hz => ?_,fun z hz hh => ?_⟩
  · by_cases hz : z ∈ U
    · rw [norm_smul,Real.norm_of_nonneg (hχ z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ z).2).trans_lt hz.2
    · simpa only [h0 hz,Pi.zero_apply,zero_smul,norm_zero] using! he
  · dsimp only
    rw [h0 (show z ∈ Uᶜ from fun h => hz.not_gt h.1),Pi.zero_apply,zero_smul]
  · dsimp only
    rw [h1 (show z ∈ B from ⟨hz,hh.le⟩),Pi.one_apply,one_smul,hu' hz]


theorem local_symmetric_change (hk : IsCompact D) (ha : a₀ ∉ D)
    {f : ℂ → Col L m} (hf : ContinuousOn f D)
    (he : 0 < ε) (h : ∀ z ∈ D, ‖f z‖ < ε/2) (hγ : ρ → ‖γ‖ < |a₀.im|) :
    ∃ g : ℂ → Col L m, Continuous g ∧ SymOn ρ Z g ∧ (∀ z, ‖g z‖ < ε) ∧
      ∀ z ∈ D, 3/2 < (invert a₀ γ z).im → g z = f z := by
  obtain ⟨g,hg,hg',h0,h1⟩ := change_local hk ha hf (half_pos he) h γ
  by_cases hρ : ρ
  · refine ⟨fun z => g z + star (g (conj z)),hg.add (continuous_star.comp
      (hg.comp continuous_star)),fun _ z _ => ?_,fun z => ?_,fun z hz hv => ?_⟩
    · simp [add_comm]
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_star]
      exact (add_lt_add (hg' _) (hg' _)).trans_eq (add_halves _)
    · have h2 := cap_disjoint (hγ hρ)
        ((show (1:ℝ) ≤ 3/2 by norm_num).trans hv.le)
      simp [h1 z hz hv,h0 _ h2.le]
  · exact ⟨g,hg,fun h => (hρ h).elim,fun z => (hg' _).trans (half_lt_self he),h1⟩

end Trunc
end Ensemble

