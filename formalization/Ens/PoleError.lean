module

public import Ens.Pole

/-! Moving a pole by a controlled distance. Uniform regularization and the quadratic far-field error. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology OAI.CrouzeixHilbert
open scoped ComplexConjugate Real
variable {K : Set ℂ} [CompactSpace K] {a b c w z : ℂ} {δ : ℝ}

def cutInv (δ : ℝ) (z : ℂ) := conj z / ((max δ ‖z‖ : ℝ) : ℂ)^2
def cutErr (δ : ℝ) (z : ℂ) := δ / (max δ ‖z‖)^2

theorem cutErr_nonneg (hδ : 0 < δ) (z : ℂ) : 0 ≤ cutErr δ z := by
  unfold cutErr
  positivity

theorem cutErr_cont (hδ : 0 < δ) : Continuous (cutErr δ) := by
  unfold cutErr
  fun_prop (disch := intros; positivity)

theorem cutInv_cont (hδ : 0 < δ) : Continuous (cutInv δ) := by
  unfold cutInv
  fun_prop (disch := intros; apply pow_ne_zero; exact_mod_cast (ne_of_gt (by positivity)))

theorem cutInv_far (_hδ : 0 < δ) (hz : δ ≤ ‖z‖) : cutInv δ z = z⁻¹ := by
  rw [cutInv,max_eq_right hz,← ofReal_pow,Complex.sq_norm,Complex.inv_def,div_eq_mul_inv]
  simp

theorem cutInv_bound (hδ : 0 < δ) (z : ℂ) : ‖cutInv δ z‖ ≤ 1/δ := by
  rw [cutInv,norm_div,norm_pow,norm_conj,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_max_of_le_left hδ.le)]
  rw [div_le_div_iff₀ (by positivity) hδ,one_mul,sq]
  exact mul_le_mul (le_max_right _ _) (le_max_left _ _) hδ.le (by positivity)

theorem cutInv_error (hδ : 0 < δ) (z : ℂ) : ‖cutInv δ z-z⁻¹‖ ≤
    (if ‖z‖ < δ then 2*‖z‖⁻¹ else 0) := by
  split_ifs with h
  · by_cases hz : z = 0
    · simp [cutInv,hz]
    have hp := norm_pos_iff.mpr hz
    have h1 := cutInv_bound hδ z
    rw [one_div] at h1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv]
    linarith [one_div_le_one_div_of_le hp h.le,one_div δ,one_div ‖z‖]
  · rw [cutInv_far hδ (le_of_not_gt h),sub_self,norm_zero]

def proxy (a b p z : ℂ) : ℂ :=
  4 * ((a-z)+(b-z)-2*((a-z)*p)) / (b-a)^2

theorem proxy_near {p : ℂ} (hδ : 0 < δ) (ha : ‖a-w‖ ≤ δ) (hb : ‖b-w‖ ≤ 4*δ)
    (hd : 2*δ ≤ ‖b-a‖) (hp : p^2*(a-z) = b-z) (hz : ‖w-z‖ ≤ 32*δ) :
    ‖proxy a b p z‖ ≤ 144/δ := by
  have ha' : ‖a-z‖ ≤ 36*δ := by
    rw [← sub_add_sub_cancel a w z]; linarith [norm_add_le (a-w) (w-z)]
  have hb' : ‖b-z‖ ≤ 36*δ := by
    rw [← sub_add_sub_cancel b w z]; linarith [norm_add_le (b-w) (w-z)]
  have he : ‖(a-z)*p‖ ≤ 36*δ := by
    have h1 : ((a-z)*p)^2 = (a-z)*(b-z) := by rw [← hp]; ring
    have h2 := congrArg norm h1
    rw [norm_pow,norm_mul (a-z) (b-z)] at h2
    nlinarith [mul_le_mul ha' hb' (norm_nonneg _) (by positivity)]
  have h3 := norm_sub_le ((a-z)+(b-z)) (2*((a-z)*p))
  rw [norm_mul,Complex.norm_ofNat] at h3
  have h4 : ‖(a-z)+(b-z)-2*((a-z)*p)‖ ≤ 144*δ := by
    linarith [norm_add_le (a-z) (b-z)]
  unfold proxy
  rw [norm_div,norm_pow,norm_mul,Complex.norm_ofNat,div_le_div_iff₀
    (by exact pow_pos (by linarith) _) hδ]
  nlinarith [mul_le_mul_of_nonneg_right h4 hδ.le]

theorem proxy_far {p : ℂ} (hδ : 0 < δ) (ha : ‖a-w‖ ≤ δ) (hb : ‖b-w‖ ≤ 4*δ)
    (hd : 2*δ ≤ ‖b-a‖) (hp : p^2*(a-z) = b-z) (hz : 32*δ ≤ ‖w-z‖)
    (he : ‖p-1‖ ≤ 1/2) :
    ‖cutInv δ (w-z) - proxy a b p z‖ ≤ 17 * cutErr δ (w-z) := by
  let B := (a-z)+(b-z)+2*((a-z)*p)
  have h1 : 1 ≤ ‖p+1‖ := by
    have hh := norm_sub_le (p+1) (p-1)
    rw [show p+1-(p-1)=2 by ring,Complex.norm_ofNat] at hh
    linarith
  have h2 : ‖(a-z)*(p-1)‖ ≤ 5*δ := by
    have hh : (a-z)*(p-1)*(p+1) = b-a := by linear_combination hp
    have hh' := norm_sub_le (b-w) (a-w)
    rw [sub_sub_sub_cancel_right] at hh'
    refine (le_mul_of_one_le_right (norm_nonneg _) h1).trans ?_
    rw [← norm_mul,hh]
    linarith
  have h3 : ‖B-4*(w-z)‖ ≤ 17*δ := by
    rw [show B-4*(w-z)=3*(a-w)+(b-w)+2*((a-z)*(p-1)) by unfold B; ring]
    refine (norm_add_le _ _).trans ?_
    have hh := norm_add_le (3*(a-w)) (b-w)
    rw [norm_mul,Complex.norm_ofNat] at hh ⊢
    linarith
  have h4 : ‖w-z‖ ≤ ‖B‖ := by
    have hh := norm_le_norm_sub_add (4*(w-z)) B
    rw [norm_sub_rev _ B,norm_mul,Complex.norm_ofNat] at hh
    linarith
  have h5 : (w-z)⁻¹ - proxy a b p z = (B-4*(w-z))/((w-z)*B) := by
    have ha0 : b-a ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz0 : w-z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hB : B ≠ 0 := norm_pos_iff.mp (by linarith)
    have h6 : ((a-z)+(b-z)-2*((a-z)*p))*B = (b-a)^2 := by
      unfold B
      linear_combination -4*(a-z)*hp
    unfold proxy
    field_simp
    linear_combination -4*(w-z)*h6
  rw [cutInv_far hδ (by linarith),h5,norm_div,norm_mul,cutErr,max_eq_right (by linarith),
    ← mul_div_assoc]
  have hp' : 0 < ‖w-z‖ := by linarith
  exact div_le_div₀ (by positivity) h3 (by positivity) (by rw [sq]; gcongr)


omit [CompactSpace K] in
theorem proxy_error {p : ℂ} (hδ : 0 < δ) (ha : ‖a-w‖ ≤ δ) (hb : ‖b-w‖ ≤ 4*δ)
    (hd : 2*δ ≤ ‖b-a‖) (hp : p^2*(a-z) = b-z)
    (he : 32*δ ≤ ‖w-z‖ → ‖p-1‖ ≤ 1/2) :
    ‖cutInv δ (w-z) - proxy a b p z‖ ≤ 150000 * cutErr δ (w-z) := by
  rcases le_total (32*δ) ‖w-z‖ with h|h
  · exact (proxy_far hδ ha hb hd hp h (he h)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (cutErr_nonneg hδ _))
  refine (norm_sub_le _ _).trans ((add_le_add (cutInv_bound hδ _)
    (proxy_near hδ ha hb hd hp h)).trans ?_)
  rw [← add_div,cutErr,← mul_div_assoc,div_le_div_iff₀ hδ (by positivity)]
  have h1 := pow_le_pow_left₀ (by positivity) (max_le (by linarith : δ ≤ 32*δ) h) 2
  nlinarith

theorem const_in_polyAlg (K : Set ℂ) [CompactSpace K] (a : ℂ) :
    ContinuousMap.const K a ∈ polyAlg K := (polyAlg K).algebraMap_mem a

theorem coordinate_in_polyAlg (K : Set ℂ) [CompactSpace K] :
    Polynomial.X.toContinuousMapOn K ∈ polyAlg K := by
  apply (polynomialFunctions K).le_topologicalClosure
  rw [← SetLike.mem_coe,polynomialFunctions_coe]
  exact ⟨Polynomial.X,rfl⟩

theorem cut_proxy (hne : K.Nonempty) (hk : IsConnected Kᶜ) (w : ℂ)
    (hi : w ∉ interior K) (hδ : 0 < δ) :
    ∃ P ∈ polyAlg K, ∀ z : K, ‖cutInv δ (w-z) - P z‖ ≤ 150000 * cutErr δ (w-z) := by
  obtain ⟨a,b,ha,hb,hb',p,hp,he⟩ := pole_branch hne hk w hi hδ
  have hd : 2*δ ≤ ‖b-a‖ := by
    have hh := norm_add_le (b-a) (a-w)
    rw [sub_add_sub_cancel] at hh
    linarith
  let S := polyAlg K
  have h (x : ℂ) := S.sub_mem (const_in_polyAlg K x) (coordinate_in_polyAlg K)
  have h1 := S.mul_mem (const_in_polyAlg K 4)
    (S.sub_mem (S.add_mem (h a) (h b))
      (S.mul_mem (const_in_polyAlg K 2) (S.mul_mem (h a) hp)))
  refine ⟨_,S.mul_mem h1 (const_in_polyAlg K ((b-a)^2)⁻¹),fun z => ?_⟩
  simpa only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    ContinuousMap.add_apply,Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,Polynomial.eval_X,proxy,
    div_eq_mul_inv] using proxy_error hδ ha hb' hd (he z).1 (he z).2

end Ensemble

