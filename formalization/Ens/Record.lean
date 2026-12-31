module

public import Ens.KernelBound
public import Ens.TestPartial

/-! A finite sup-norm product recording all of the ordered partials on Q. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff Real ComplexConjugate
variable {Q U : Set ℂ} {n q h j : ℕ} {f g : ℂ → ℂ} {R : ℝ}

abbrev Record (Q : Set ℂ) (q : ℕ) := (j : Fin (q+1)) → Directions j → C(Q,ℂ)

def record (Q : Set ℂ) (q : ℕ) (f : ℂ → ℂ) : Record Q q :=
  if hf : ContDiff ℝ q f then
    fun j v => ⟨fun x => realPartial v f x,(continuous_iff_continuousAt.2
      fun _ => partial_continuous v hf.contDiffAt (Nat.le_of_lt_succ j.isLt)).comp
        continuous_subtype_val⟩
  else 0

theorem rec_apply (hf : ContDiff ℝ q f) (j : Fin (q+1)) (v : Directions j) (x : Q) :
    record Q q f j v x = realPartial v f x := by simp only [record,dite_eq_left hf]; rfl

theorem rec_add (Q : Set ℂ) (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g) :
    record Q q (f+g) = record Q q f + record Q q g := by
  funext j v
  ext x : 1
  simp only [Pi.add_apply,ContinuousMap.add_apply,rec_apply (f := f+g) (hf.add hg),rec_apply hf,rec_apply hg]
  have hj : (↑j.val : WithTop ℕ∞) ≤ q := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold realPartial
  rw [iteratedFDeriv_add_apply (hf.of_le hj).contDiffAt (hg.of_le hj).contDiffAt]
  rfl

theorem rec_sub (Q : Set ℂ) (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g) :
    record Q q (f-g) = record Q q f - record Q q g := by
  funext j v
  ext x : 1
  simp only [Pi.sub_apply,ContinuousMap.sub_apply,rec_apply (f := f-g) (hf.sub hg),rec_apply hf,rec_apply hg]
  have hj : (↑j.val : WithTop ℕ∞) ≤ q := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold realPartial
  rw [iteratedFDeriv_sub_apply (hf.of_le hj).contDiffAt (hg.of_le hj).contDiffAt]
  rfl

theorem rec_smul (Q : Set ℂ) (hf : ContDiff ℝ q f) (a : ℂ) :
    record Q q (a • f) = a • record Q q f := by
  have hh : ContDiff ℝ q (a • f) := hf.const_smul a
  funext j v
  ext x : 1
  simp only [Pi.smul_apply,ContinuousMap.smul_apply,rec_apply hh,rec_apply hf]
  exact partial_smul (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)) _ _ _

@[simp] theorem rec_zero (Q : Set ℂ) (q : ℕ) : record Q q 0 = 0 := by
  simpa using rec_sub Q (f := 0) (g := 0) (q := q) contDiff_const contDiff_const

theorem rec_sum {ι : Type*} {t : Finset ι} {F : ι → ℂ → ℂ} (Q : Set ℂ)
    (hf : ∀ i, ContDiff ℝ q (F i)) :
    record Q q (∑ i ∈ t, F i) = ∑ i ∈ t, record Q q (F i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,rec_add Q (g := ∑ x ∈ t, F x) (hf i)
      (by rw [show (∑ x ∈ t, F x) = fun z => ∑ x ∈ t, F x z by ext1; simp];
          exact ContDiff.sum (fun a _ => hf a)),ih]

section
variable [CompactSpace Q]

theorem rec_bound {C : ℝ} (hf : ContDiff ℝ q f) (hC : 0 ≤ C)
    (h : ∀ j : Fin (q+1), ∀ v : Directions j, ∀ z ∈ Q, ‖realPartial v f z‖ ≤ C) :
    ‖record Q q f‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun j =>
    (pi_norm_le_iff_of_nonneg hC).mpr fun v => (ContinuousMap.norm_le _ hC).mpr fun z => ?_
  rw [rec_apply hf]
  exact h _ _ _ z.property

theorem rec_kernelInv_bound (n : ℕ) (hq : q ≤ n) (hQ : Q ⊆ closedBall (0:ℂ) R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → tsupport g ⊆ closedBall 0 R →
      ‖record Q q (kernelInv n g)‖ ≤ C * (eLpNorm g 3).toReal := by
  choose c hc h using fun i : (j : Fin (q+1)) × Directions j =>
    partial_ct_bound n 0 ((Nat.le_of_lt_succ i.1.isLt).trans hq) i.2 R
  let A := ((π:ℂ) * (n.factorial:ℂ))⁻¹
  refine ⟨‖A‖ * ∑ i, c i,mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => hc i),
    fun g hg hs => ?_⟩
  have ht : HasCompactSupport g :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hs
  change ‖record Q q (A • cTransform n 0 g)‖ ≤ _
  rw [rec_smul Q (smooth_nat (cTransform_smooth n 0 hg ht) q),norm_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine rec_bound (smooth_nat (cTransform_smooth _ _ hg ht) _)
    (mul_nonneg (Finset.sum_nonneg fun i _ => hc i) ENNReal.toReal_nonneg) ?_
  intro j v z hz
  exact (h ⟨j,v⟩ g hg hs z (hQ hz)).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ _)) ENNReal.toReal_nonneg)


end

structure RecConv (Q : Set ℂ) (q : ℕ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  seq : ∀ n, ContDiff ℝ q (F n)
  lim : ContDiff ℝ q f
  conv : ∀ {j}, j ≤ q → ∀ v : Directions j, TendstoUniformlyOn
    (fun n => realPartial v (F n)) (realPartial v f) atTop Q

variable {F G : ℕ → ℂ → ℂ}

theorem RecConv.tendsto [CompactSpace Q] (hf : RecConv Q q F f) :
    Tendsto (fun n => record Q q (F n)) atTop (𝓝 (record Q q f)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro v
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  have hh := tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
    (hf.conv (Nat.le_of_lt_succ j.isLt) v)
  simpa only [rec_apply (hf.seq _),show ⇑(record Q q f j v) = realPartial v f ∘
    (Subtype.val : Q → ℂ) from funext (rec_apply hf.lim j v)] using hh

theorem RecConv.mono (hf : RecConv Q q F f) (hj : j ≤ q) : RecConv Q j F f :=
  ⟨fun n => (hf.seq n).of_le (by exact_mod_cast hj),hf.lim.of_le (by exact_mod_cast hj),
    fun hk => hf.conv (hk.trans hj)⟩

def dir (b : Bool) (f : ℂ → ℂ) (z : ℂ) := fderiv ℝ f z (axis b)

theorem dir_smooth (hf : ContDiff ℝ (q+1 : ℕ) f) (b) : ContDiff ℝ q (dir b f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem RecConv.dir (hf : RecConv Q (q+1) F f) (b) :
    RecConv Q q (fun n => Ensemble.dir b (F n)) (Ensemble.dir b f) := by
  refine ⟨fun n => dir_smooth (hf.seq n) _,dir_smooth hf.lim _,fun {j} hj v => ?_⟩
  have hj' : j+1 ≤ q+1 := by omega
  have hh := hf.conv hj' (Fin.snoc v b)
  have e (g : ℂ → ℂ) (hg : ContDiff ℝ (q+1:ℕ) g) :
      realPartial (Fin.snoc v b) g = realPartial v (Ensemble.dir b g) := by
    rw [partial_last (hg.of_le (by exact_mod_cast hj')),Fin.snoc_last,Fin.init_snoc]
    rfl
  simpa only [e _ (hf.seq _),e _ hf.lim] using hh

theorem RecConv.add (hf : RecConv Q q F f) (hg : RecConv Q q G g) :
    RecConv Q q (fun n => F n + G n) (f+g) := by
  refine ⟨fun n => (hf.seq n).add (hg.seq n),hf.lim.add hg.lim,fun {j} hj v => ?_⟩
  have e (f g : ℂ → ℂ) (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g) :
      realPartial v (f+g) = realPartial v f + realPartial v g := by
    funext x
    unfold realPartial
    rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hj)).contDiffAt
      (hg.of_le (by exact_mod_cast hj)).contDiffAt]
    rfl
  simp only [e _ _ (hf.seq _) (hg.seq _),e _ _ hf.lim hg.lim]
  exact (hf.conv hj v).add (hg.conv hj v)

theorem RecConv.start (hf : RecConv Q q F f) : TendstoUniformlyOn F f atTop Q := by
  have he (f : ℂ → ℂ) : realPartial (j := 0) (fun _ => false) f = f := funext (partial_zero _ _)
  simpa only [he] using hf.conv (Nat.zero_le q) (fun _ => false)

theorem recConv_succ (hF : ∀ n, ContDiff ℝ (q+1:ℕ) (F n)) (hf : ContDiff ℝ (q+1:ℕ) f)
    (h : TendstoUniformlyOn F f atTop Q)
    (hd : ∀ b, RecConv Q q (fun n => dir b (F n)) (dir b f)) : RecConv Q (q+1) F f := by
  refine ⟨hF,hf,fun {j} hj v => ?_⟩
  cases j with
  | zero =>
    have he (f : ℂ → ℂ) : realPartial v f = f := funext (partial_zero _ _)
    simpa only [he]
  | succ j =>
    simp only [partial_last ((hF _).of_le (by exact_mod_cast hj)),
      partial_last (hf.of_le (by exact_mod_cast hj))]
    exact (hd (v (Fin.last j))).conv (by omega) (Fin.init v)


theorem recConv_zero (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (h : TendstoUniformlyOn F f atTop Q) : RecConv Q 0 F f := by
  refine ⟨fun n => by simpa using hF n,by simpa using hf,fun {j} hj v => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hj
  have he (f : ℂ → ℂ) : realPartial v f = f := funext (partial_zero _ _)
  simpa only [he]

theorem recConv_const (Q : Set ℂ) (hf : ContDiff ℝ q f) : RecConv Q q (fun _ => f) f := by
  refine ⟨fun _ => hf,hf,fun {j} hj v => ?_⟩
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun _ _ _ => by simpa

theorem RecConv.prodStart [CompactSpace Q] (hf : RecConv Q q F f) (hg : RecConv Q q G g) :
    TendstoUniformlyOn (fun n => F n * G n) (f*g) atTop Q := by
    let H (f : ℂ → ℂ) (hf : Continuous f) : C(Q,ℂ) := ⟨_,hf.comp continuous_subtype_val⟩
    have h1 : Tendsto (fun n => H _ (hf.seq n).continuous) atTop (𝓝 (H _ hf.lim.continuous)) :=
      ContinuousMap.tendsto_iff_tendstoUniformly.mpr
        (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hf.start)
    have h2 : Tendsto (fun n => H _ (hg.seq n).continuous) atTop (𝓝 (H _ hg.lim.continuous)) :=
      ContinuousMap.tendsto_iff_tendstoUniformly.mpr
        (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hg.start)
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp (h1.mul h2))
theorem RecConv.mul [CompactSpace Q] (hf : RecConv Q q F f) (hg : RecConv Q q G g) :
    RecConv Q q (fun n => F n * G n) (f*g) := by
  induction q generalizing F G f g with
  | zero =>
    exact recConv_zero (fun n => ((hf.seq n).mul (hg.seq n)).continuous)
      (hf.lim.mul hg.lim).continuous (hf.prodStart hg)
  | succ q ih =>
    refine recConv_succ (fun n => (hf.seq n).mul (hg.seq n)) (hf.lim.mul hg.lim) (hf.prodStart hg) fun b => ?_
    have he (f g : ℂ → ℂ) (hf : ContDiff ℝ (q+1 : ℕ) f) (hg : ContDiff ℝ (q+1 : ℕ) g) :
        Ensemble.dir b (f*g) = f * Ensemble.dir b g + Ensemble.dir b f * g := by
      funext x
      simp only [Ensemble.dir,fderiv_mul ((hf.differentiable (by simp)) x)
        ((hg.differentiable (by simp)) x),add_apply,
        smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
      ring
    simp only [he _ _ (hf.seq _) (hg.seq _),he _ _ hf.lim hg.lim]
    exact (ih (hf.mono (Nat.le_succ _)) (hg.dir b)).add (ih (hf.dir b) (hg.mono (Nat.le_succ _)))

end Ensemble

