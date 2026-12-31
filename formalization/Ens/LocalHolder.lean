module

public import Ens.Statement
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Two-point local Hölder estimates in real normed spaces. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ContDiff
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ} {s t : ℕ} {f g : E → F} {v : E → G} {x : E}

def LocalPower (α : ℝ) (f : E → F) : Prop :=
  ∀ x, ∃ S ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ S, ∀ z ∈ S, ‖f y - f z‖ ≤ C * dist y z ^ α

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem LocalPower.rewrite (hf : LocalPower α f)
    (he : ∀ x y, ‖v x - v y‖ = ‖f x - f y‖) : LocalPower α v := by
  intro x
  obtain ⟨S,hS,C,hC,h⟩ := hf x
  exact ⟨S,hS,C,hC,fun y hy z hz => (he y z).trans_le (h y hy z hz)⟩

theorem localPower_of_diff (ha : α ≤ 1) (hf : ContDiff ℝ 1 f) : LocalPower α f := by
  intro x
  obtain ⟨C,S,hS,h⟩ := (hf.contDiffAt (x := x)).exists_lipschitzOnWith
  refine ⟨S ∩ ball x (1/2),inter_mem hS (ball_mem_nhds _ (by norm_num)),C,C.coe_nonneg,?_⟩
  intro y hy z hz
  by_cases he : y = z
  · rw [he,sub_self,norm_zero]; positivity
  have hd : dist y z ≤ 1 := by
    linarith [dist_triangle_right y z x,mem_ball.mp hy.2,mem_ball.mp hz.2]
  rw [← dist_eq_norm]
  refine (h.dist_le_mul _ hy.1 _ hz.1).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  simpa using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd ha

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem LocalPower.add (hf : LocalPower α f) (hg : LocalPower α g) :
    LocalPower α (fun x => f x + g x) := by
  intro x
  obtain ⟨S,hS,C,hC,h⟩ := hf x
  obtain ⟨T,hT,D,hD,k⟩ := hg x
  refine ⟨S ∩ T,inter_mem hS hT,C+D,by positivity,fun y hy z hz => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h y hy.1 z hz.1) (k y hy.2 z hz.2))

omit [NormedSpace ℝ E] in
theorem LocalPower.bilinear (B : F →L[ℝ] G →L[ℝ] H)
    (hf : LocalPower α f) (hv : LocalPower α v) (hf' : Continuous f) (hv' : Continuous v) :
    LocalPower α (fun y => B (f y) (v y)) := by
  intro x
  obtain ⟨S,hS,C,hC,h⟩ := hf x
  obtain ⟨T,hT,D,hD,k⟩ := hv x
  let A := ‖f x‖+1
  let M := ‖v x‖+1
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have ha : {y | ‖f y‖ < A} ∈ 𝓝 x := hf'.norm.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (lt_add_one _))
  have hm : {y | ‖v y‖ < M} ∈ 𝓝 x := hv'.norm.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (lt_add_one _))
  refine ⟨(S ∩ T) ∩ ({y | ‖f y‖ < A} ∩ {y | ‖v y‖ < M}),
    inter_mem (inter_mem hS hT) (inter_mem ha hm),‖B‖*A*D+‖B‖*C*M,by positivity,?_⟩
  intro y hy z hz
  rw [show B (f y) (v y) - B (f z) (v z) =
    B (f y) (v y - v z) + B (f y - f z) (v z) by simp [map_sub],add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((B.le_opNorm₂ _ _).trans ?_)
    ((B.le_opNorm₂ _ _).trans ?_))
  · rw [mul_assoc _ D]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_of_lt hy.2.1) (norm_nonneg B))
      (k y hy.1.2 z hz.1.2) (norm_nonneg _) (by positivity)
  · rw [mul_right_comm _ M,mul_assoc _ C]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h y hy.1.1 z hz.1.1) (norm_nonneg B))
      (le_of_lt hz.2.2) (norm_nonneg _) (by positivity)


omit [NormedSpace ℝ E] in
theorem LocalPower.comp_outer {g : F → G} (hf : LocalPower α f) (hf' : Continuous f)
    (hg : ∀ x, ContDiffAt ℝ 1 g (f x)) : LocalPower α (g ∘ f) := by
  intro x
  obtain ⟨S,hS,C,hC,h⟩ := hf x
  obtain ⟨D,T,hT,k⟩ := (hg x).exists_lipschitzOnWith
  refine ⟨S ∩ f ⁻¹' T,inter_mem hS (hf'.continuousAt.preimage_mem_nhds hT),D*C,by positivity,
    fun y hy z hz => ?_⟩
  rw [← dist_eq_norm, Function.comp_apply, Function.comp_apply,mul_assoc]
  refine (k.dist_le_mul _ hy.2 _ hz.2).trans (mul_le_mul_of_nonneg_left ?_ D.coe_nonneg)
  rw [dist_eq_norm]
  exact h _ hy.1 _ hz.1

omit [NormedSpace ℝ G] in
theorem LocalPower.comp_inner {g : F → G} (ha : 0 ≤ α) (hg : LocalPower α g)
    (hf : ContDiff ℝ 1 f) : LocalPower α (g ∘ f) := by
  intro x
  obtain ⟨S,hS,C,hC,h⟩ := hg (f x)
  obtain ⟨D,T,hT,k⟩ := (hf.contDiffAt (x := x)).exists_lipschitzOnWith
  refine ⟨f ⁻¹' S ∩ T,inter_mem (hf.continuous.continuousAt.preimage_mem_nhds hS) hT,
    C*D^α,by positivity,fun y hy z hz => ?_⟩
  rw [mul_assoc, ← Real.mul_rpow D.coe_nonneg dist_nonneg]
  exact (h _ hy.1 _ hz.1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (k.dist_le_mul _ hy.2 _ hz.2) ha) hC)

structure HClass (s : ℕ) (α : ℝ) (f : E → F) : Prop where
  exp : α ∈ Icc (0 : ℝ) 1
  smooth : ContDiff ℝ s f
  holder : 0 < α → LocalPower α (iteratedFDeriv ℝ s f)

theorem HClass.regular (hf : HClass s α f) (S : Set E) :
    Regular S s α (S.domRestrict f) := by
  refine ⟨univ,isOpen_univ,subset_univ _,f,fun _ => rfl,hf.smooth.contDiffOn,?_⟩
  intro ha x _
  obtain ⟨T,hT,C,hC,h⟩ := hf.holder ha x
  obtain ⟨W,hWT,hW,hx⟩ := _root_.mem_nhds_iff.mp hT
  refine ⟨W,hW,hx,subset_univ _,⟨C,hC⟩,fun y hy z hz => ?_⟩
  rw [edist_dist,edist_dist,Real.coe_toNNReal _ ha.le,ENNReal.ofReal_rpow_of_nonneg
    dist_nonneg ha.le,dist_eq_norm]
  refine (ENNReal.ofReal_le_ofReal (h _ (hWT hy) _ (hWT hz))).trans_eq ?_
  rw [ENNReal.ofReal_mul hC]
  exact congrArg (· * ENNReal.ofReal (dist y z ^ α)) (@ENNReal.ofReal_coe_nnreal ⟨C,hC⟩)

theorem HClass.of_succ (ha : α ∈ Icc (0 : ℝ) 1) (hf : ContDiff ℝ (s+1 : ℕ) f) :
    HClass s α f := by
  refine ⟨ha,hf.of_le (by exact_mod_cast s.le_succ),fun _ =>
    localPower_of_diff ha.2 (hf.iteratedFDeriv_right ?_)⟩
  rw [add_comm]
  simp

theorem HClass.mono (hf : HClass s α f) (h : t ≤ s) : HClass t α f := by
  rcases eq_or_lt_of_le h with rfl|ht
  · exact hf
  · exact .of_succ hf.exp (hf.smooth.of_le (by exact_mod_cast Nat.succ_le_of_lt ht))

theorem hClass_zero (ha : α ∈ Icc (0 : ℝ) 1) (hf : Continuous f)
    (h : 0 < α → LocalPower α f) : HClass 0 α f :=
  ⟨ha,by simpa using hf,fun hα => (h hα).rewrite fun x y => by
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map]⟩

theorem HClass.localPower (hf : HClass 0 α f) (ha : 0 < α) : LocalPower α f :=
  (hf.holder ha).rewrite fun x y => by
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map]

theorem HClass.der (hf : HClass (s+1) α f) :
    HClass s α (fderiv ℝ f) :=
  ⟨hf.exp,hf.smooth.fderiv_right (by simp),fun ha => (hf.holder ha).rewrite fun x y => by
    rw [iteratedFDeriv_succ_eq_comp_right (n := s), iteratedFDeriv_succ_eq_comp_right (n := s),
      Function.comp_apply, Function.comp_apply,← dist_eq_norm,← dist_eq_norm]
    exact ((continuousMultilinearCurryRightEquiv' ℝ s E F).symm.isometry.dist_eq
              (iteratedFDeriv ℝ s (fderiv ℝ f) x) (iteratedFDeriv ℝ s (fderiv ℝ f) y)).symm⟩

theorem HClass.of_der (hf : ContDiff ℝ (s+1 : ℕ) f) (h : HClass s α (fderiv ℝ f)) :
    HClass (s+1) α f :=
  ⟨h.exp,hf,fun ha => (h.holder ha).rewrite fun x y => by
    rw [iteratedFDeriv_succ_eq_comp_right (n := s), iteratedFDeriv_succ_eq_comp_right (n := s),
      Function.comp_apply, Function.comp_apply,← dist_eq_norm,← dist_eq_norm]
    exact (continuousMultilinearCurryRightEquiv' ℝ s E F).symm.isometry.dist_eq _ _
    ⟩

theorem HClass.add (hf : HClass s α f) (hg : HClass s α g) :
    HClass s α (fun x => f x + g x) := by
  change HClass s α (f+g)
  refine ⟨hf.exp,hf.smooth.add hg.smooth,fun ha => ?_⟩
  rw [show iteratedFDeriv ℝ s (f+g) = fun x => iteratedFDeriv ℝ s f x +
    iteratedFDeriv ℝ s g x from funext fun x =>
      iteratedFDeriv_add_apply hf.smooth.contDiffAt hg.smooth.contDiffAt]
  exact (hf.holder ha).add (hg.holder ha)

end Ensemble

