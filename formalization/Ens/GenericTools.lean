module

public import Ens.Change
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Normed.Operator.Banach

/-! Topological steps for genericity, including real affine perturbations. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Set Filter Topology

theorem transfer_closure {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {s : Set Y} {t : Set Z} {f : Y → Z} (hf : Continuous f)
    (h : ∀ y ∈ s, f y ∈ closure t) {y : Y} (hy : y ∈ closure s) :
    f y ∈ closure t :=
  closure_minimal (fun y hy => h y hy) (isClosed_closure.preimage hf) hy

theorem dense_compl_of_interior_empty {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (h : interior s = ∅) : Dense sᶜ := by
  rw [dense_iff_closure_eq, closure_compl, h, compl_empty]

theorem dense_all {Y I : Type*} [TopologicalSpace Y] [BaireSpace Y] [Countable I]
    {P : I → Y → Prop} (ho : ∀ i, IsOpen {y | P i y}) (hd : ∀ i, Dense {y | P i y}) :
    Dense {y | ∀ i, P i y} := by
  rw [ofPred_forall]
  exact dense_iInter_of_isOpen ho hd

theorem dense_of_updates {I V : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace V]
    (s : Set (I → V)) (hs : s.Nonempty)
    (h : ∀ b ∈ s, ∀ i v, Function.update b i v ∈ closure s) : Dense s := by
  obtain ⟨a,ha⟩ := hs
  intro b
  have hstep (t : Finset I) :
      (fun i => if i ∈ t then b i else a i) ∈ closure s := by
    induction t using Finset.induction_on with
    | empty => simpa using (subset_closure ha : a ∈ closure s)
    | @insert i t _ ih =>
      have hcont : Continuous (fun v : I → V => Function.update v i (b i)) :=
        (continuous_update i).comp (continuous_id.prodMk continuous_const)
      have he : (fun j => if j ∈ insert i t then b j else a j) =
          Function.update (fun j => if j ∈ t then b j else a j) i (b i) := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      rw [he]
      exact transfer_closure hcont (fun v hv => h v hv i (b i)) ih
  simpa using hstep Finset.univ

theorem has_interval {s : Set ℝ} (hs : (interior s).Nonempty) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ s := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x-r/2,x+r/2,by linarith,fun y hy => hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1,hy.2]

theorem isOpenMap_affine {F : Type} [RCLike F] (w : F) :
    IsOpenMap fun p : F × F => p.1 + p.2 * w := by
  let L : (F × F) →L[F] F :=
    ContinuousLinearMap.fst F F F + w • ContinuousLinearMap.snd F F F
  have he : (fun p : F × F => p.1 + p.2 * w) = L := by
    funext p
    change p.1 + p.2 * w = p.1 + w * p.2
    rw [mul_comm]
  rw [he]
  exact L.isOpenMap (fun x => ⟨(x,0), by rw [← he]; simp⟩)

theorem isOpenMap_real_affine {w : ℂ} (hw : w.im ≠ 0) :
    IsOpenMap fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * w := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    + w • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he : (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * w) = L := by
    funext p
    change (p.1:ℂ) + p.2 * w = p.1 + w * p.2
    rw [mul_comm]
  rw [he]
  apply L.isOpenMap
  intro z
  refine ⟨(z.re - z.im / w.im * w.re, z.im / w.im), ?_⟩
  rw [← he]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hw]

end Ensemble

