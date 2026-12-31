module

public import Ens.Lift
public import Ens.ClosureDual

/-! Scalar uniform generators and their use in a shared row of third-power integrable products. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

variable {ι : Type} [Fintype ι] {b' : ι → ℝ → ℝ}

def recColumn (Q : Set ℂ) (hf : ContDiff ℝ q f) : Polynomial ℂ →ₗ[ℂ] Record Q q where
  toFun P := record Q q (f * ev P)
  map_add' P R := by
    have he : ev (P+R) = ev P + ev R := by ext1; simp [ev]
    rw [he,mul_add]
    exact rec_add Q (f := f * ev P) (g := f * ev R) (hf.mul (smooth_nat (ev_smooth P) q))
      (hf.mul (smooth_nat (ev_smooth R) q))
  map_smul' a P := by
    have he : ev (a • P) = a • ev P := by ext1; simp [ev,Polynomial.eval_smul]
    rw [he,mul_smul_comm]
    exact rec_smul Q (f := f * ev P) (hf.mul (smooth_nat (ev_smooth P) q)) _

theorem record_norm_eval [CompactSpace Q] (F : Record Q q)
    (j : Fin (q+1)) (v : Directions j) (z : Q) : ‖F j v z‖ ≤ ‖F‖ :=
  ((F j v).norm_coe_le_norm z).trans ((norm_le_pi_norm (F j) v).trans (norm_le_pi_norm F j))

def rowVal (b : ι → ℝ → ℝ) (P : ι → Polynomial ℂ) : ℂ → ℂ :=
  ∑ i, vertical (b i) * ev (P i)

def RowDense (Q : Set ℂ) (b : ι → ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Continuous f → ∀ ε : ℝ, 0 < ε →
    ∃ P : ι → Polynomial ℂ, ∀ z ∈ Q, ‖rowVal b P z - f z‖ < ε

theorem vertical_cont (ha : Continuous a) : Continuous (vertical a) :=
  ofRealCLM.continuous.comp (ha.comp continuous_im)

theorem rowVal_cont (h : ∀ i, Continuous (b' i)) (P : ι → Polynomial ℂ) :
    Continuous (rowVal b' P) := by
  unfold rowVal
  rw [show (∑ i, vertical (b' i) * ev (P i)) = fun z =>
    ∑ i, (vertical (b' i) * ev (P i)) z by ext1; simp]
  exact continuous_finsetSum _ (fun i _ => (vertical_cont (h i)).mul (ev_entire (P i)).continuous)

theorem rowDense_of_dual [CompactSpace Q] (hb : ∀ i, Continuous (b' i))
    (h : ∀ L : RecDual Q 0, (∀ i P, L (record Q 0 (vertical (b' i) * ev P)) = 0) →
      ∀ f, ContDiff ℝ ∞ f → L (record Q 0 f) = 0) :
    RowDense Q b' := by
  intro f hf ε hε
  obtain ⟨g,hg,he,_⟩ := hf.exists_contDiff_approx (n := ⊤)
    (ε := fun _ => ε/2) continuous_const (fun _ => half_pos hε)
  have hi (i) : ContDiff ℝ (0:ℕ) (vertical (b' i)) := by simpa using vertical_cont (hb i)
  obtain ⟨P,hP⟩ := approx_sum_of_dual (fun i => recColumn Q (hi i)) (x := record Q 0 g)
    (fun L hL => h L hL g hg) (half_pos hε)
  refine ⟨P,fun z hz => ?_⟩
  have hj (i) : ContDiff ℝ (0:ℕ) (vertical (b' i) * ev (P i)) :=
    (hi i).mul (smooth_nat (ev_smooth _) _)
  change ‖(∑ i, record Q 0 (vertical (b' i) * ev (P i))) - _‖ < _ at hP
  rw [← rec_sum Q hj] at hP
  have hh := (record_norm_eval _ 0 (fun _ => false) ⟨z,hz⟩).trans_lt hP
  have ha : ContDiff ℝ (0:ℕ) (rowVal b' P) := by simpa using rowVal_cont hb P
  change ‖((record Q 0 (rowVal b' P) - record Q 0 g) _ _) _‖ < _ at hh
  simp only [Pi.sub_apply,ContinuousMap.sub_apply,rec_apply ha,rec_apply (smooth_nat hg 0),
    partial_zero] at hh
  have he' := he z
  rw [dist_eq_norm] at he'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g z) _).trans_lt
    ((add_lt_add hh he').trans_eq (add_halves ε))


def baseRow (s : ℕ) (a : ℝ → ℝ) (i : Fin (s+2)) (y : ℝ) :=
  if i.val < s+1 then y^i.val else ip s a y

theorem baseRow_low (s : ℕ) (a : ℝ → ℝ) {j : ℕ} (hj : j < s+1) :
    baseRow s a ⟨j,by omega⟩ = fun y => y^j := by
  funext y
  simp [baseRow,hj]

@[simp] theorem baseRow_first (s : ℕ) (a : ℝ → ℝ) :
    baseRow s a 0 = fun _ => 1 := by ext1; simp [baseRow]

theorem baseRow_top (s : ℕ) (a : ℝ → ℝ) :
    baseRow s a (Fin.last (s+1)) = ip s a := by
  funext y
  simp [baseRow]

theorem baseRow_cont (s : ℕ) (ha : Continuous a) (i) : Continuous (baseRow s a i) := by
  unfold baseRow
  split_ifs
  · fun_prop
  · exact ip_cont ha _

theorem closed_ann {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] (L : D →L[ℂ] ℂ)
    {B : Set D} (h : ∀ x ∈ B, L x = 0) {x} (hx : x ∈ closure B) : L x = 0 :=
  (isClosed_eq L.continuous continuous_const).closure_subset
    (closure_mono (show B ⊆ {x | L x = 0} from fun x => h x) hx)

theorem comp_enlarge (hc : IsCompact Q) :
    ∃ R : ℝ, 0 < R ∧ Q ⊆ ball 0 R := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  exact ⟨|R|+1,by positivity,hR.trans (closedBall_subset_ball (by linarith [le_abs_self R]))⟩

theorem baseRow_dense (hc : IsCompact Q) (s : ℕ) :
    ∃ a : ℝ → ℝ, LipschitzWith 1 a ∧ RowDense Q (baseRow s a) := by
  obtain ⟨R,hR,hQ⟩ := comp_enlarge hc
  let T := closedBall (0:ℂ) (R+2)
  have ht : IsCompact T := isCompact_closedBall _ _
  obtain ⟨u,hu⟩ := weight_exists ht
  obtain ⟨v,hv,h⟩ := hu.approx
  obtain ⟨a,ha,he⟩ := lifted_lip (B := 1) (fun i => (hv i).smooth)
    (fun i y => by simpa only [Real.norm_eq_abs,abs_of_pos ((hv i).pos y),NNReal.coe_one]
      using (hv i).le y) h s
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hc
  refine ⟨a,ha,rowDense_of_dual (baseRow_cont s ha.continuous) fun L hL f hf => ?_⟩
  have h1 : Moments (s+1) L := by
    intro j hj P
    have hh := hL ⟨j,by omega⟩ P
    rw [baseRow_low s a hj] at hh
    exact hh
  obtain ⟨W,hW⟩ := h1.factor (Nat.succ_pos _) hR hQ ht (Subset.refl _)
  have h2 (P : Polynomial ℂ) : W (actThree ht u P) = 0 := by
    have hh := hL (Fin.last (s+1)) P
    rw [baseRow_top,he.apply ht hW (Nat.succ_pos _)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ kappa_ne)
  rw [← hW f hf]
  exact closed_ann W (B := range (actThree ht u)) (fun x ⟨P,hP⟩ => hP ▸ h2 P) (hu.dense _ (dbJ_inf hf _).continuous)


theorem cube_sum_cont (hc : IsCompact T) {F : ι → ℂ → ℂ} (h : ∀ i, Continuous (F i)) :
    cube T (∑ i, F i) = ∑ i, cube T (F i) := by
  have ha (t : Finset ι) : Continuous (∑ i ∈ t, F i) := by
    rw [show (∑ i ∈ t, F i) = fun z => ∑ i ∈ t, F i z by ext1; simp]
    exact continuous_finsetSum _ fun i _ => h i
  suffices ∀ t : Finset ι, cube T (∑ i ∈ t, F i) = ∑ i ∈ t, cube T (F i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [cube_eq (show InThree T 0 from MemLp.zero)]
    rfl
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,cube_add
      (inThree_cont hc (h i)) (inThree_cont hc (ha t)),ih]

theorem RowDense.annihilate (hd : RowDense T b') (hc : IsCompact T)
    (hb : ∀ j, Continuous (b' j)) (W : ThreeDual T)
    (hw : ∀ j P, W (actThree hc (cube T (vertical (b' j))) P) = 0)
    (hf : Continuous f) : W (cube T f) = 0 := by
  choose P hP using fun i : ℕ => hd f hf (1/((i:ℝ)+1)) (by positivity)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have ht : Tendsto (fun n => cube T (rowVal b' (P n))) atTop (𝓝 (cube T f)) := by
    refine cube_bounded_limit hc (fun i => inThree_cont hc (rowVal_cont hb _)) (inThree_cont hc hf)
      (C := 1+C) ?_ ?_
    · intro i
      filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
      have h1 : 1/((i:ℝ)+1) ≤ 1 := div_le_self (by norm_num) (by simp)
      linarith [norm_le_norm_sub_add (rowVal b' (P i) z) (f z),hP i z hz,hC z hz]
    · filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hP i z hz).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_nhds_unique (W.continuous.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  have h (i) : Continuous (vertical (b' i) * ev (P n i)) :=
    (vertical_cont (hb i)).mul (ev_entire _).continuous
  simp only [Function.comp_apply,rowVal,cube_sum_cont hc h,map_sum]
  symm
  apply Finset.sum_eq_zero
  intro i _
  have he := hw i (P n i)
  rwa [actThree,multThree_cube hc _ (inThree_cont hc (vertical_cont (hb i)))] at he

end Ensemble

