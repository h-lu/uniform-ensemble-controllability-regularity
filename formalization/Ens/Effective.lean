module

public import Ens.Coordinates
public import Ens.Tietze

/-! Effective polynomial rows in local spectral coordinates. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Module

theorem rowDep_root {M : Mat ℂ n n} {z : ℂ} (h : M.charpoly.IsRoot z) :
    RowDep Finset.univ (M - z • (1 : Mat ℂ n n)) := by
  let A := ContinuousMap.const Unit M
  have hp : 0 < finrank ℂ (rowSpace M z) := by
    rw [rowSpace_finrank]
    exact eigen_dim_pos (RingHom.id ℂ) A ((fiber_iff _ _ () z).mpr h)
  have hn := finrank_pos_iff.mp hp
  obtain ⟨b,hb⟩ := exists_ne (0 : rowSpace M z)
  have he := mem_rowSpace.mp b.property
  refine ⟨b.val.ofLp,?_,?_⟩
  · rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
      he, sub_self]
  · by_contra! hc
    exact hb (Subtype.ext (PiLp.ext fun i => hc i (Finset.mem_univ _)))

variable {V : Set ℂ} {s : ℕ}

theorem left_section (ho : IsOpen V) (hu : V.Nonempty)
    {M : ℂ → Mat ℂ n n} (hd : ContDiffOn ℝ s M V)
    (hm : ∀ z ∈ V, (M z).charpoly.IsRoot z) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ ∃ (a : ℂ → Vec ℂ n) (i : Fin n),
      (∀ j, ContDiffOn ℝ s (fun z => a z j) W) ∧
      ∀ z ∈ W, a z ∈ rowSpace (M z) z ∧ a z i ≠ 0 := by
  let v (z : ℂ) := M z - z • (1 : Mat ℂ n n)
  have hv (i j) : (fun z => v z i j) ∈ smoothRing s V :=
    (mat_smooth_iff.mp hd i j).sub (contDiffOn_id.mul (contDiffOn_const (c := (1 : Mat ℂ n n) i j)))
  obtain ⟨T,hT,hTo,hTn,b,hb,hb'⟩ := patch_relation (smoothRing s V) Finset.univ
    (fun z i j => v z i j) ho hu (fun _ h => ContDiffOn.continuousOn h) hv
    (fun z hz => rowDep_root (hm z hz))
  have hb'' (i) : ContDiffOn ℝ s (b i) V := hb i
  obtain ⟨x,hx⟩ := hTn
  obtain ⟨i,_,hi⟩ := (hb' x hx).2
  obtain ⟨W,hW,hWo,hWn,hWi⟩ := open_ne_zero hTo ((hb'' i).continuousOn.mono hT) hx hi
  refine ⟨W,hW.trans hT,hWo,hWn,fun z => WithLp.toLp 2 (fun j => b j z),i,
    fun j => (hb'' j).mono (hW.trans hT),fun z hz => ⟨mem_rowSpace.mpr ?_,hWi z hz⟩⟩
  have he : (fun i => b i z) ᵥ* v z = 0 := by
    rw [Matrix.vecMul_eq_sum]
    exact (hb' z (hW hz)).1
  rw [show v z = M z - z • (1 : Mat ℂ n n) from rfl,Matrix.vecMul_sub,Matrix.vecMul_smul,
    Matrix.vecMul_one,sub_eq_zero] at he
  exact he


variable {Q : Set ℂ} [CompactSpace X]

/-- Realizing arbitrary scalar targets on a compact patch by lifting in one
coordinate and continuously extending the resulting scalar function. -/
theorem dense_effective (hQ : IsCompact Q) {g : ℂ → X} (hg : ContinuousOn g Q)
    (hi : InjOn g Q) {D : C(X,Mat ℂ n n)} {B : C(X,Mat ℂ n m)} (hc : Controllable D B)
    {a : ℂ → Vec ℂ n} {i : Fin n} (ha : ∀ j, ContinuousOn (fun z => a z j) Q)
    (he : ∀ z ∈ Q, a z ∈ rowSpace (D (g z)) z ∧ a z i ≠ 0)
    (f : C(Q,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Fin m → Polynomial ℂ, ∀ z : Q,
      ‖(∑ j, (p j).eval z.val * (∑ l, a z l * B (g z) l j)) - f z‖ < ε := by
  have _ := isCompact_iff_compactSpace.mp hQ
  have hg' := continuousOn_iff_continuous_domRestrict.mp hg
  have ha' (j) : Continuous (fun z : Q => a z j) :=
    continuousOn_iff_continuous_domRestrict.mp (ha j)
  let π : C(X,Vec ℂ n) → C(Q,ℂ) := fun v =>
    ⟨fun z => pairRow (a z) (v (g z)), by
      change Continuous (fun z : Q => ∑ l, a z l * v (g z) l)
      exact continuous_finsetSum _ fun l _ => (ha' l).mul
        ((PiLp.continuous_apply 2 _ l).comp (v.continuous.comp hg'))⟩
  have hπ : Continuous π := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun t : C(X,Vec ℂ n) × Q => ∑ l, a t.2 l * t.1 (g t.2) l)
    exact continuous_finsetSum _ fun l _ => ((ha' l).comp continuous_snd).mul
      ((PiLp.continuous_apply 2 _ l).comp (continuous_fst.eval (hg'.comp continuous_snd)))
  have hs : Function.Surjective π := by
    intro t
    obtain ⟨u,hu⟩ := tietze_complex (hg'.isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h)))
      ⟨fun z => t z / a z i,t.continuous.div (ha' i) fun z => (he z z.property).2⟩
    refine ⟨⟨fun x => u x • EuclideanSpace.single i 1,u.continuous.smul continuous_const⟩,?_⟩
    ext z : 1
    change pairRow (a z) (u (Q.domRestrict g z) • EuclideanSpace.single i 1) = _
    rw [hu,map_smul,smul_eq_mul]
    change t z / a z i * ((a z).ofLp ⬝ᵥ Pi.single i 1) = _
    rw [dotProduct_single_one]
    exact div_mul_cancel₀ _ (he z z.property).2
  obtain ⟨p,hp⟩ := Metric.denseRange_iff.mp
    (hs.denseRange.comp ((controllable_iff_generate D B).mp hc) hπ) f ε hε
  refine ⟨p,fun z => ?_⟩
  let L := (pairRow (a z)).comp (ContinuousMap.evalCLM ℂ (g z))
  have hL (v) : L (act D v) = z.val * L v :=
    pairRow_eigen (he z z.property).1 (v (g z))
  have h := (ContinuousMap.dist_apply_le_dist z).trans_lt hp
  rw [dist_comm,dist_eq_norm] at h
  change ‖L (generate D B p) - f z‖ < ε at h
  rw [eigen_generate B hL] at h
  have hl (j) : L (column B j) = ∑ l, a z l * B (g z) l j := by
    change (∑ l, a z l * (column B j (g z)) l) = _
    simp only [column_apply]
  simpa only [hl] using h


def OneRowDense (V : Set ℂ) (F : Fin m → ℂ → ℂ) : Prop :=
  ∀ Q ⊆ V, IsCompact Q → ∀ f : C(Q,ℂ), ∀ ε : ℝ, 0 < ε →
    ∃ p : Fin m → Polynomial ℂ, ∀ z : Q,
      ‖(∑ j, (p j).eval z.val * F j z) - f z‖ < ε

theorem effective_row {S : Set (Vec ℝ 2)} (hS : IsCompact S) (hi : (interior S).Nonempty)
    (hn : 0 < n) (hs : 0 < s) {D : C(S,Mat ℂ n n)} {B : C(S,Mat ℂ n m)}
    (hc : Controllable D B) (hD : SmoothExtension s D) (hB : SmoothExtension s B) :
    ∃ (W : Set ℂ) (F : Fin m → ℂ → ℂ), IsOpen W ∧ W.Nonempty ∧
      (∀ j, ContDiffOn ℝ s (F j) W) ∧ OneRowDense W F := by
  have _ := isCompact_iff_compactSpace.mp hS
  obtain ⟨V,g,M,N,hVo,hVn,hg,hg',hM,hN,h⟩ := local_coordinates hS hi hn hs hc hD hB
  obtain ⟨W,hW,hWo,hWn,a,i,ha,ha'⟩ := left_section hVo hVn hM
    (fun z hz => by rw [(h z hz).1]; exact (h z hz).2.2)
  let F := fun (j : Fin m) (z : ℂ) => ∑ l, a z l * N z l j
  refine ⟨W,F,hWo,hWn,fun j => ContDiffOn.sum (fun l _ =>
    (ha l).mul ((mat_smooth_iff.mp hN l j).mono hW)),?_⟩
  intro Q hQ hQc f ε hε
  have he (z) (hz : z ∈ Q) : a z ∈ rowSpace (D (g z)) z ∧ a z i ≠ 0 := by
    rw [← (h z (hW (hQ hz))).1]
    exact ha' z (hQ hz)
  obtain ⟨p,hp⟩ := dense_effective hQc (hg.mono (hQ.trans hW)) (hg'.mono (hQ.trans hW))
    hc (fun j => (ha j).continuousOn.mono hQ) he f hε
  refine ⟨p,fun z => ?_⟩
  simpa only [F,(h z (hW (hQ z.property))).2.1] using hp z

end Ensemble

