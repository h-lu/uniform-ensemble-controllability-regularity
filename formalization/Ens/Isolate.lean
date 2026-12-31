module

public import Ens.Frequency

/-! Isolation of one coefficient by an estimate uniform in the truncation of the series. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

variable {h e d : ℕ} {t : ℝ} {L : RecDual Q q} {W : ThreeDual T}

open scoped Real
variable {r α : ℝ} {c : ℕ → ℝ} {m : ℕ}

theorem tone_convergence (hc : IsCompact T) (hf : Continuous f) (hl : Limited r m c)
    (hr : Rate r α) (W : ThreeDual T) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, W (cube T (f * vertical (mode c 0 j))))
      atTop (𝓝 (W (cube T (f * vertical (tone c 0))))) := by
  let G := fun N => ∑ j ∈ Finset.range N, f * vertical (mode c 0 j)
  have hg (j) : Continuous (f * vertical (mode c 0 j)) :=
    hf.mul (vertical_cont (by unfold mode; fun_prop))
  have hg' (N) : Continuous (G N) := by
    rw [show G N = fun z => ∑ j ∈ Finset.range N, (f * vertical (mode c 0 j)) z by
      ext1; simp [G]]
    exact continuous_finsetSum _ (fun i _ => hg i)
  have he (N) (z : ℂ) : G N z = f z * ((∑ j ∈ Finset.range N, mode c 0 j z.im : ℝ) : ℂ) := by
    simp [G,Finset.mul_sum,vertical]
  have hb (N) (z : ℂ) : ‖G N z‖ ≤ ‖f z‖ * (1-r)⁻¹ := by
    rw [he,norm_mul,norm_real,← tsum_geometric_of_lt_one hr.pos.le hr.lt]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sum_le_of_le _ (fun j _ => hl.bound (Nat.zero_le _) j z.im)).trans
      ((summable_geometric_of_lt_one hr.pos.le hr.lt).sum_le_tsum _
        (fun j _ => pow_nonneg hr.pos.le j))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have ht : Tendsto (fun N => cube T (G N)) atTop (𝓝 (cube T (f * vertical (tone c 0)))) := by
    refine cube_bounded_limit hc (fun N => inThree_cont hc (hg' _))
      (inThree_mul hc (inThree_cont hc hf) (vertical_cont (hl.cont hr (Nat.zero_le m))))
      (C := C * (1-r)⁻¹) ?_ ?_
    · intro N
      filter_upwards [ae_restrict_mem hc.measurableSet] with z hz using
        (hb N z).trans (mul_le_mul_of_nonneg_right (hC z hz) (inv_nonneg.mpr (sub_nonneg.mpr hr.lt.le)))
    · refine ae_of_all _ fun z => ?_
      simp only [he]
      exact ((continuous_ofReal.tendsto _).comp
        (hl.summable hr (Nat.zero_le _) z.im).hasSum.tendsto_sum_nat).const_mul _
  have h1 (N) : W (cube T (G N)) =
      ∑ j ∈ Finset.range N, W (cube T (f * vertical (mode c 0 j))) := by
    induction N with
    | zero =>
      have hz : cube T 0 = 0 := by rw [cube_eq (show InThree T 0 from MemLp.zero)]; rfl
      simp [G,hz]
    | succ N ih =>
      rw [show G (N+1) = G N + f * vertical (mode c 0 N) from Finset.sum_range_succ _ _,
        cube_add (inThree_cont hc (hg' _)) (inThree_cont hc (hg _)),map_add,ih,
        Finset.sum_range_succ]
  exact (W.continuous.continuousAt.tendsto.comp ht).congr h1


theorem tone_error (hc : IsCompact T) (hf : Continuous f) (hl : Limited r m c) (hr : Rate r α)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t : ℝ, 1 ≤ |t| → |t|^e * ‖osc W f t‖ ≤ C) (n : ℕ) :
    (freq n)^e * ‖W (cube T ((f * wave (-freq n)) * vertical (tone c 0))) -
      (c n:ℂ)/2 * W (cube T f)‖ ≤ (1-r)⁻¹ * (2^e * C) := by
  have ht := tone_convergence hc (f := f * wave (-freq n))
    (hf.mul (wave_inf _).continuous) hl hr W
  refine le_of_tendsto (((ht.sub_const ((c n:ℂ)/2 * W (cube T f))).norm).const_mul (freq n ^ e)) ?_
  filter_upwards [eventually_gt_atTop n] with N hN
  let F := fun j => W (cube T ((f * wave (-freq n)) * vertical (mode c 0 j)))
  let G := fun j => if j = n then (c n:ℂ)/2 * W (cube T f) else 0
  have he : ∑ j ∈ Finset.range N, G j = (c n:ℂ)/2 * W (cube T f) := by
    simp only [G,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left hN]
  change freq n ^ e * ‖∑ j ∈ Finset.range N, F j - _‖ ≤ _
  rw [← he,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (pow_nonneg (freq_pos n).le _)).trans ?_
  rw [Finset.mul_sum,← tsum_geometric_of_lt_one hr.pos.le hr.lt]
  refine (Finset.sum_le_sum (fun j _ => mode_error hc hf hl hC h n j)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((summable_geometric_of_lt_one hr.pos.le hr.lt).sum_le_tsum _
    (fun j _ => pow_nonneg hr.pos.le j)) (by positivity)


def amp (d m : ℕ) (r : ℝ) (i : Fin d) (n : ℕ) :=
  if n % d = i.val then r^n / freq n^m else 0

def share (d m : ℕ) (r : ℝ) (i : Fin d) :=
  if i.val = 0 then (fun _ : ℝ => (1:ℝ)) else tone (amp d m r i) 0

theorem amp_limited (hr : Rate r α) (i : Fin d) (m : ℕ) : Limited r m (amp d m r i) := by
  intro n
  have hp := hr.pos
  have hq := freq_pos n
  unfold amp
  split_ifs
  · exact ⟨by positivity,(div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')).le⟩
  · rw [zero_mul]
    exact ⟨le_rfl,by positivity⟩

theorem share_cont (hr : Rate r α) (i : Fin d) (m : ℕ) : Continuous (share d m r i) := by
  unfold share
  split_ifs
  · exact continuous_const
  · exact (amp_limited hr i m).cont hr (Nat.zero_le _)

theorem share_bound (hr : Rate r α) (i : Fin d) (m : ℕ) (y : ℝ) :
    ‖share d m r i y‖ ≤ (1-r)⁻¹ := by
  unfold share
  split_ifs
  · rw [norm_one,← one_div,le_div_iff₀ (sub_pos.mpr hr.lt)]
    linarith [hr.pos]
  · exact (amp_limited hr i m).tone_bound hr _

theorem share_error (hc : IsCompact T) (hf : Continuous f)
    (hr : Rate r α) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 1 ≤ |t| → |t|^(m+1) * ‖osc W f t‖ ≤ C)
    (i l : Fin d) (hi : i.val ≠ 0) (n : ℕ) (hn : n % d = i.val) :
    freq n ^ (m+1) * ‖W (cube T ((f * wave (-freq n)) * vertical (share d m r l))) -
      (if l = i then ((r^n / freq n^m:ℝ):ℂ)/2 * W (cube T f) else 0)‖ ≤
      (1-r)⁻¹ * (2^(m+1)*C) + C := by
  have h1 : 0 < 1-r := sub_pos.mpr hr.lt
  unfold share
  split_ifs with hl hli
  · exact (hi ((congrArg Fin.val hli).symm.trans hl)).elim
  · have he : vertical (fun _ => 1) = 1 := by ext1; simp [vertical]
    rw [he,mul_one,sub_zero]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    simpa only [abs_neg,abs_of_pos (freq_pos n),osc] using
      h (-freq n) (by rw [abs_neg,abs_of_pos (freq_pos n)]; exact freq_ge _)
  · subst l
    refine le_add_of_le_of_nonneg ?_ hC
    have he : amp d m r i n = r^n / freq n^m := by simp [amp,hn]
    simpa only [he] using tone_error hc hf (amp_limited hr i m) hr hC h n
  · rename_i hli
    have hh : n % d ≠ l.val := fun he => hli (Fin.ext (he.symm.trans hn))
    refine le_add_of_le_of_nonneg ?_ hC
    have he : amp d m r l n = 0 := by simp [amp,hh]
    simpa only [he,ofReal_zero,zero_div,zero_mul] using
      tone_error hc hf (amp_limited hr l m) hr hC h n


theorem unbounded_amp (hr : Rate r α) {i : Fin d} {c : ℂ} {D : ℝ}
    (hm : ∀ n : ℕ, n % d = i.val →
      freq n ^ (m+1) * ‖((r^n / freq n^m:ℝ):ℂ)/2 * c‖ ≤ D) : c = 0 := by
  by_contra he
  have h1 := norm_pos_iff.mpr he
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hr.growth).eventually
    (eventually_gt_atTop (2*D/‖c‖))
  obtain ⟨k,hk⟩ := eventually_atTop.1 ht
  let n := i.val+d*k
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by have := i.isLt; omega)
  have hh := hk n (by unfold n; nlinarith)
  rw [div_lt_iff₀ h1,mul_pow] at hh
  have hn := hm n (by simp [n,Nat.mod_eq_of_lt i.isLt])
  have hp := hr.pos
  have hq := freq_pos n
  rw [norm_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_ofNat,pow_succ] at hn
  field_simp at hn
  unfold freq at hn
  linarith

theorem separate_share [CompactSpace Q] (hc : IsCompact T)
    (hr : Rate r α) {L : Fin d → RecDual Q q} {W : Fin d → ThreeDual T}
    (hW : ∀ i, Represents h (L i) (W i)) (he : m+1+q ≤ h)
    (h0 : ∀ f, ContDiff ℝ ∞ f →
      ∑ i, W i (cube T (f * vertical (share d m r i))) = 0)
    (hf : ContDiff ℝ ∞ f) : ∀ i, W i (cube T f) = 0 := by
  have hs (i : Fin d) (hi : i.val ≠ 0) (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) : W i (cube T f) = 0 := by
    choose C hC hval using fun i => fourier_estimate hc (hW i) he hf
    let D := fun l => (1-r)⁻¹ * (2^(m+1)*C l) + C l
    refine unbounded_amp (m := m) (i := i) (D := ∑ l, D l) hr ?_
    intro n hn
    let G := fun l => W l (cube T ((f * wave (-freq n)) * vertical (share d m r l)))
    let H := fun l => if l = i then ((r^n / freq n^m:ℝ):ℂ)/2 * W l (cube T f) else (0:ℂ)
    have h1 : ∑ l, G l = 0 := h0 _ (wave_mul_inf hf _)
    have h2 : ∑ l, H l = ((r^n / freq n^m:ℝ):ℂ)/2 * W i (cube T f) := by simp [H]
    rw [← h2,← norm_neg,← zero_sub,← h1,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (pow_nonneg (freq_pos n).le _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _ => share_error (W := W l) hc hf.continuous hr (hC l)
      (hval l) i l hi n hn)
  intro i
  by_cases hi : i.val = 0
  · have hh := h0 _ hf
    rw [Finset.sum_eq_single i] at hh
    · have he' : vertical (share d m r i) = 1 := by ext1; simp [vertical,share,hi]
      rwa [he',mul_one] at hh
    · intro l _ hli
      have hl : l.val ≠ 0 := fun h => hli (Fin.ext (h.trans hi.symm))
      rw [share,ite_eq_right hl]
      have ht := tone_convergence hc hf.continuous (amp_limited hr l m) hr (W l)
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_))
      symm
      exact Finset.sum_eq_zero fun j _ => hs l hl _ (hf.mul (vertical_smooth (by unfold mode; fun_prop)))
    · simp
  · exact hs i hi f hf

end Ensemble

