module

public import Ens.RemoveCap

/-! A countable choice of exterior inversions covers every possible first contact. -/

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

variable {d : ℕ → ℂ}

def radii (n : ℕ) := 1/((n:ℝ)+1)

theorem radii_pos (n) : 0 < radii n := by unfold radii; positivity

theorem radii_small (he : 0 < ε) : ∃ n, radii n < ε :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he)).exists

theorem choose_gamma (hd : DenseRange d) (ha : a₀ ≠ z) (hr : dist z a₀ < r/10) :
    ∃ j, d j ≠ 0 ∧ ‖d j‖ < r/2 ∧ 2 < (invert a₀ (d j) z).im := by
  let U := {γ : ℂ | ‖γ‖ < r/2 ∧ 2 < (invert a₀ γ z).im}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const)))
  let γ := (3:ℂ) * Complex.I * (a₀-z)
  have he : invert a₀ γ z = 3*Complex.I :=
    mul_inv_cancel_right₀ (sub_ne_zero.mpr ha) _
  have hγ : γ ∈ U := by
    refine ⟨?_,by rw [he]; norm_num⟩
    unfold γ
    rw [norm_mul,norm_mul,Complex.norm_I,← dist_eq_norm,dist_comm]
    norm_num
    linarith [dist_nonneg (x := z) (y := a₀)]
  obtain ⟨j,hj,hj'⟩ := hd.exists_mem_open ho ⟨γ,hγ⟩
  refine ⟨j,fun h => ?_,hj,hj'⟩
  rw [h] at hj'
  norm_num [invert] at hj'

theorem choose_cap [CompactSpace M] (hd : DenseRange d) (hk : IsClosed K)
    (hz : z ∈ M) (hc : z ∈ closure (exterior M)) (hx : z ∉ K)
    (hρ : ρ → z.im ≠ 0) :
    ∃ i j n, d i ∈ exterior M ∧ d j ≠ 0 ∧ (ρ → ‖d j‖ < |(d i).im|) ∧
      z ∈ cap (d i) (d j) 2 ∧ (∀ w ∈ K, (invert (d i) (d j) w).im ≤ 1) ∧
      (∀ w ∈ M, radii n ≤ dist w (d i)) := by
  obtain ⟨R,hR,hR'⟩ := Metric.isOpen_iff.mp hk.isOpen_compl _ hx
  let r := if ρ then min R |z.im| else R
  have hr : 0 < r := by
    unfold r
    split
    · exact lt_min hR (abs_pos.mpr (hρ ‹ρ›))
    · exact hR
  have hrR : r ≤ R := by unfold r; split; exact min_le_left _ _; exact le_rfl
  obtain ⟨i,hi,hi'⟩ := hd.exists_mem_open (isOpen_ball.inter (exterior_open M))
    (mem_closure_iff_nhds.mp hc _ (ball_mem_nhds z (by positivity : 0 < r/10)))
  have hi0 := exterior_sub _ hi'
  have hi1 : dist (d i) z < r/10 := hi
  have hne : d i ≠ z := fun h => hi0 (h.symm ▸ hz)
  obtain ⟨j,hj,hj',hjz⟩ := choose_gamma hd hne (by rw [dist_comm]; exact hi1)
  have hkM : IsCompact M := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp hkM.isClosed.isOpen_compl _ hi0
  obtain ⟨n,hn⟩ := radii_small hδ
  refine ⟨i,j,n,hi',hj,fun h => ?_,hjz,fun w hw => ?_,fun w hw => ?_⟩
  · have him : r ≤ |z.im| := by simp [r,h]
    rw [dist_eq_norm] at hi1
    have hi2 := (Complex.abs_im_le_norm _).trans_lt hi1
    rw [Complex.sub_im,abs_lt] at hi2
    rcases le_abs.mp him with hl|hl
    · linarith [hi2.1,le_abs_self (d i).im]
    · linarith [hi2.2,neg_le_abs (d i).im]
  · by_contra! hw'
    apply hR' _ hw
    rw [mem_ball]
    linarith [cap_bound hw'.le,dist_triangle w (d i) z]
  · exact hn.le.trans (le_of_not_gt (fun h => he (mem_ball.mpr h) hw))

def AllCaps (d : ℕ → ℂ) (y : Dir ρ Z L m) :=
  ∀ i j n, d j ≠ 0 → (ρ → ‖d j‖ < |(d i).im|) →
    ∀ H ∈ CapData Z L m (d i) (d j) (radii n),
      ∀ ε > 0, CapRequest (d i) (d j) (radii n) y H ε


variable [CompactSpace Z]

theorem all_caps_generic (hs : SymSet ρ Z) (d : ℕ → ℂ) :
    ∀ᶠ y : Dir ρ Z L m in residual _, AllCaps d y := by
  refine eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n => ?_
  by_cases h : d j ≠ 0 ∧ (ρ → ‖d j‖ < |(d i).im|)
  · exact (cap_generic hs h.1 h.2 (radii_pos n)).mono fun _ h _ _ => h
  · exact Eventually.of_forall fun _ hj h' => (h ⟨hj,h'⟩).elim

theorem AllCaps.obs_subset (hv : AllCaps d v₁) (hd : DenseRange d)
    (hk : IsCompact K) (hc : IsConnected Kᶜ) (hρ : ρ → ∀ z ∈ Z, z.im = 0 → z ∈ K) :
    obstruction K v₁ ⊆ K := by
  let M := obstruction K v₁
  have hm : IsCompact M := obs_compact (isCompact_iff_compactSpace.mpr inferInstance)
  let : CompactSpace M := isCompact_iff_compactSpace.mp hm
  rcases M.eq_empty_or_nonempty with he|hne
  · exact he.subset.trans (empty_subset _)
  have hb : (Kᶜ ∩ exterior M).Nonempty := by
    obtain ⟨C,hC⟩ := hk.isBounded.subset_closedBall 0
    let R := |C| + ‖coord (K := M)‖ + 1
    have hr : 0 < R := by unfold R; positivity
    have hr' : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real,Real.norm_of_nonneg hr.le]
    refine ⟨(R:ℂ),fun hx => ?_,exterior_big hne ?_⟩
    · have hle := mem_closedBall_zero_iff.mp (hC hx)
      unfold R at *
      linarith [norm_nonneg (coord (K := M)),le_abs_self C]
    · rw [hr']
      unfold R
      linarith [abs_nonneg C]
  have hsub : Kᶜ ⊆ exterior M := by
    refine hc.isPreconnected.subset_of_closure_inter_subset (exterior_open _) hb ?_
    intro z hz
    by_cases h : z ∈ M
    · obtain ⟨i,j,n,hi,hj,hγ,hz',hK,hM⟩ := choose_cap hd hk.isClosed h hz.1 hz.2
        (fun h' e => hz.2 (hρ h' z (obs_sub h) e))
      have hs : M ⊆ safePart Z (d i) (radii n) :=
        fun w hw => ⟨obs_sub hw,hM w hw⟩
      exact (disjoint_left.mp
        (remove_cap hk.isClosed hK hi hs (hv i j n hj hγ)) hz' h).elim
    · exact exterior_closed h hz.1
  exact compl_subset_compl.mp (hsub.trans (exterior_sub _))

theorem relative_generic (hs : SymSet ρ Z) :
    ∀ᶠ y : Dir ρ Z 1 m in residual _, ∀ K : Set ℂ, IsCompact K → IsConnected Kᶜ →
      (ρ → ∀ z ∈ Z, z.im = 0 → z ∈ K) →
      ∀ H : C(Z,Col 1 m), (∀ z : Z, z.val ∈ K → H z = 0) → CanApprox K y H := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq ℂ
  filter_upwards [all_caps_generic hs d] with v hv
  intro K hk hc hρ H hH
  exact zero_on_obs fun z hz => hH z (hv.obs_subset hd hk hc hρ hz)

end Trunc
end Ensemble

