module

public import Ens.Orders

/-! Uniform primary interpolation on a graph separated in each spectrum. -/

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

def deltaPoly (z w : ℂ) (L : ℕ) :=
  1 - (1 - C ((z-w)⁻¹ ^ L) * (Polynomial.X - C w)^L)^L

theorem delta_at (hne : z ≠ w) (T : Op n) (L : ℕ) (a) :
    aeval T (deltaPoly z w L) a ≡ a [SMOD lost T z L] := by
  symm
  have h : Polynomial.X - C z ∣ 1 - C ((z-w)⁻¹ ^ L) * (Polynomial.X - C w)^L := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simp [sub_ne_zero.mpr hne]
  have hd : (Polynomial.X - C z)^L ∣ 1 - deltaPoly z w L := by
    rw [deltaPoly,sub_sub_cancel]
    exact pow_dvd_pow_of_dvd h _
  simpa only [map_sub,map_one,LinearMap.sub_apply,one_apply_eq_self] using
    SModEq.sub_mem.mpr (show aeval T 1 a - aeval T (deltaPoly z w L) a ∈ lost T z L from
      by rw [← LinearMap.sub_apply,← map_sub]; exact lost_of_dvd hd T a)

theorem delta_off (T : Op n) (z w) (L : ℕ) (a) :
    aeval T (deltaPoly z w L) a ∈ lost T w L := by
  apply lost_of_dvd
  let Q := C ((z-w)⁻¹ ^ L) * (Polynomial.X - C w)^L
  have h := sub_dvd_pow_sub_pow 1 (1-Q) L
  rw [one_pow,sub_sub_cancel] at h
  exact dvd_trans (dvd_mul_left _ _) h

theorem pow_bound (T : Op n) {C : ℝ} (hc : 0 ≤ C) (h : ∀ a, ‖T a‖ ≤ C * ‖a‖)
    (k : ℕ) (a : V n) : ‖(T ^ k) a‖ ≤ C^k * ‖a‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hc)

variable [CompactSpace X]

theorem op_bound (D : C(X,Square n)) (x : X) (a : V n) : ‖op (D x) a‖ ≤ ‖act D‖ * ‖a‖ := by
  have hc : ‖ContinuousMap.const X a‖ ≤ ‖a‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  exact ((act D (ContinuousMap.const X a)).norm_coe_le_norm x).trans
    (((act D).le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))

theorem shift_bound (hw : (x,w) ∈ graph D) (a : V n) :
    ‖shift (op (D x)) w a‖ ≤ (‖act D‖+‖act D‖) * ‖a‖ := by
  rw [shift_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (op_bound _ _ _) ((norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_right (graph_bound hw) (norm_nonneg _))))

theorem delta_bound (D : C(X,Square n)) (hd : 0 < δ) (L : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x z w, (x,w) ∈ graph D → δ ≤ dist z w → ∀ a : V n,
      ‖aeval (op (D x)) (deltaPoly z w L) a‖ ≤ M * ‖a‖ := by
  let C₀ := 1 + δ⁻¹ ^ L * (‖act D‖ + ‖act D‖) ^ L
  have h0 : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨1 + C₀^L,le_add_of_nonneg_right (by positivity),fun x z w hw h a => ?_⟩
  let A := op (D x)
  let B := 1 - C ((z-w)⁻¹ ^ L) * (Polynomial.X - C w)^L
  have h1 (v : V n) : ‖aeval A B v‖ ≤ C₀ * ‖v‖ := by
    rw [show B = _ from rfl,map_sub,map_one,map_mul,aeval_C,map_pow (aeval A),← shift_eval,
      LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,algebraMap_end_apply]
    unfold C₀
    rw [add_mul,one_mul,mul_assoc]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,norm_pow,norm_inv,← dist_eq_norm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by simpa only [one_div] using one_div_le_one_div_of_le hd h) L) (pow_bound _ (by positivity) (shift_bound hw) _ _)
        (norm_nonneg _) (by positivity)
  change ‖aeval A (1-B^L) a‖ ≤ _
  rw [map_sub,map_one,map_pow,LinearMap.sub_apply,one_apply_eq_self,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (pow_bound _ h0 h1 L a))


omit [CompactSpace X] in
theorem count_slice (D : C(X,Square n)) {s : Finset ℂ}
    (h : ∀ z ∈ s, (x,z) ∈ graph D) : s.card ≤ n := by
  have hs : s ⊆ (roots D x).toFinset := fun z hz =>
    Multiset.mem_toFinset.mpr (graph_iff.mp (h z hz))
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans_eq (root_card _ _))

omit [CompactSpace X] in
theorem isolate_bound {s : Finset ℂ} (h : ∀ w ∈ s, z ≠ w) (hm : 1 ≤ M)
    (hb : ∀ w ∈ s, ∀ a : V n, ‖aeval T (deltaPoly z w L) a‖ ≤ M * ‖a‖) (a : V n) :
    ∃ b, ‖b‖ ≤ M^s.card * ‖a‖ ∧ b ≡ a [SMOD lost T z L] ∧ ∀ w ∈ s, b ∈ lost T w L := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,by simp,SModEq.rfl,by simp⟩
  | @insert w s hw ih =>
    obtain ⟨b,hb',he,hs⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
      (fun v hv => hb v (Finset.mem_insert_of_mem hv))
    let c := aeval T (deltaPoly z w L) b
    have hh := h w (Finset.mem_insert_self _ _)
    refine ⟨c,?_,(delta_at hh _ _ _).trans he,?_⟩
    · rw [Finset.card_insert_of_notMem hw,pow_succ',mul_assoc]
      exact (hb w (Finset.mem_insert_self _ _) b).trans
        (mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hm))
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hvs
    · exact delta_off _ _ _ _ _
    · rw [← SModEq.zero]
      simpa only [map_zero] using aeval_mod (SModEq.zero.mpr (hs v hvs)) (deltaPoly z w L)

structure Regular (D : C(X,Square n)) (Γ Λ : Set (X × ℂ)) (L : ℕ) (M : ℝ) : Prop where
  bound : 1 ≤ M
  lift : ∀ x z, (x,z) ∈ Γ → ∀ a : V n, ∃ b, ‖b‖ ≤ M * ‖a‖ ∧
    b ≡ a [SMOD lost (op (D x)) z L] ∧ ∀ w, (x,w) ∈ Λ → z ≠ w → b ∈ lost (op (D x)) w L

theorem level_regular (hk : IsCompact Γ) (hΓ : Γ ⊆ levelGraph D k \ levelGraph D (2*k))
    (L) : ∃ M : ℝ, Regular D Γ (levelGraph D k) L M := by
  obtain ⟨δ,hd,h⟩ := separated hk hΓ
  obtain ⟨C,hC,hb⟩ := delta_bound D hd L
  refine ⟨C^n,one_le_pow₀ hC,fun x z hz a => ?_⟩
  have hs : {w | (x,w) ∈ levelGraph D k ∧ z ≠ w}.Finite :=
    (graph_fin D x).subset fun _ h => h.1.1
  let s := hs.toFinset
  have he (w) : w ∈ s ↔ (x,w) ∈ levelGraph D k ∧ z ≠ w := hs.mem_toFinset
  have hw (w) (h : w ∈ s) : (x,w) ∈ graph D := ((he w).mp h).1.1
  obtain ⟨b,hb',hbz,hbw⟩ := isolate_bound (L := L) (T := op (D x)) (z := z) (s := s)
    (fun w h => ((he w).mp h).2) hC (fun w h' => hb x z w (hw w h')
      (h x z w hz ((he w).mp h').1 ((he w).mp h').2)) a
  exact ⟨b,hb'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC (count_slice D hw)) (norm_nonneg _)),hbz,
    fun w h' hn => hbw w ((he w).mpr ⟨h',hn⟩)⟩


omit [CompactSpace X] in
theorem regular_bounded {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
    (hD : ∀ x, D x = (A x).map ι) (h : BoundedProjections ι A) (L : ℕ) :
    ∃ M, Regular D (graph D) (graph D) L M := by
  obtain ⟨C,_,h⟩ := h
  refine ⟨max 1 C,le_max_left _ _,fun x z hz a => ?_⟩
  have he : op (D x) = operator ι A x := by rw [hD]; rfl
  change z ∈ spectrum ℂ (op (D x)) at hz
  rw [he] at hz ⊢
  obtain ⟨P,hP,hg,hf,hz'⟩ := h x z hz
  refine ⟨P a,(P.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (hP.trans (le_max_right 1 C)) (norm_nonneg _)),?_,
    fun w _ hn => primary_lost hn (hg _) L⟩
  refine primary_induction (operator ι A x) (p := fun b =>
    P b ≡ b [SMOD lost (operator ι A x) z L]) ?_ (by rw [map_zero]) ?_ a
  · intro w _ b hb
    by_cases eq : w = z
    · subst w
      rw [hf b hb]
    rw [hz' w eq b hb]
    exact (SModEq.zero.mpr (primary_lost eq hb _)).symm
  · intro u v hu hv
    rw [map_add]
    exact hu.add hv

end Primary
end Ensemble
