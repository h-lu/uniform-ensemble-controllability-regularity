module

public import Ens.RootAvoid

/-! Small changes of the unchanged columns exclude one unwanted functional at finitely many roots. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

open Filter Topology

/-- The row in the old coordinates corresponding to extraction of column j
after adding multiples of column j to the other columns. -/
def tilted (ι : K →+* ℂ) (j : Fin m) (r : Fin m → K) (i : Fin m) :=
  if j = i then 1 else -ι (r i)

theorem tilted_continuous {ι : K →+* ℂ} (hι : Continuous ι) (j : Fin m) :
    Continuous (tilted ι j) := by
  apply continuous_pi
  intro i
  by_cases h : j = i
  · simp only [tilted,h,ite_true]; exact continuous_const
  · simp only [tilted,h,ite_false]; exact (hι.comp (continuous_apply _)).neg

theorem tilted_dense (ι : K →+* ℂ) (j : Fin m) {S : Submodule ℂ (Fin m → ℂ)}
    (hs : S ≠ ⊤) : Dense {r | tilted ι j r ∉ S} := by
  change Dense (tilted ι j ⁻¹' (S : Set (Fin m → ℂ)))ᶜ
  apply dense_compl_of_interior_empty
  by_contra h
  obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr h
  have hall (a : Fin m → K) : tilted ι j a ∈ S := by
    let F := fun t : K => r + t • (a - r)
    have hF : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : F 0 = r := by simp [F]
    have htend : Tendsto F (𝓝 (0:K)) (𝓝 r) := h0 ▸ hF.tendsto 0
    have ht : ∀ᶠ t in 𝓝 (0:K), tilted ι j (F t) ∈ S :=
      htend (mem_interior_iff_mem_nhds.mp hr)
    obtain ⟨t,ht,hne⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := ({0}:Set K)ᶜ))).and
      eventually_mem_nhdsWithin).exists
    have hi : ι t ≠ 0 := fun he => hne (ι.injective (he.trans (map_zero ι).symm))
    have he : tilted ι j (F t) - tilted ι j r =
        ι t • (tilted ι j a - tilted ι j r) := by
      funext i
      by_cases hji : j = i <;> simp [tilted,hji,F]; ring
    have hr' : tilted ι j r ∈ S := by have hx := interior_subset hr; exact hx
    have hv := S.sub_mem ht hr'
    rw [he, S.smul_mem_iff hi, S.sub_mem_iff_left hr'] at hv
    exact hv
  have hj : Pi.single j (1:ℂ) ∈ S := by
    convert hall 0 using 1
    funext i
    by_cases h : j = i <;> simp [tilted,h,Ne.symm]
  have hi (i : Fin m) : Pi.single i (1:ℂ) ∈ S := by
    by_cases he : j = i
    · rwa [← he]
    convert S.sub_mem hj (hall (Pi.single i 1)) using 1
    funext a
    by_cases ha : a = j
    · subst a; simp [tilted,he]
    by_cases hai : a = i
    · subst a; simp [tilted,he,ha]
    · simp [tilted,Ne.symm ha,ha,hai]
  apply hs
  apply top_unique
  intro v _
  have he : v = ∑ i, v i • Pi.single i (1:ℂ) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact S.sum_mem fun i _ => S.smul_mem _ (hi i)


variable [CompactSpace X] (D : C(X,Mat ℂ n n)) (B : C(X,Mat ℂ n m))

/-- The subspace of possible column evaluations at z. -/
def evaluationRows (z : ℂ) : Submodule ℂ (Fin m → ℂ) where
  carrier := {a | ∃ L : ProfileDual X n, (∀ f, L (act D f) = z * L f) ∧ testInput B L = a}
  zero_mem' := ⟨0, fun _ => by simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨L,hL,rfl⟩ ⟨H,hH,rfl⟩
    exact ⟨L+H,fun f => by rw [add_apply,hL,hH,add_apply,mul_add], map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨L,hL,rfl⟩
    refine ⟨a • L,fun f => ?_,map_smul _ _ _⟩
    change a * L (act D f) = z * (a * L f)
    rw [hL,mul_left_comm]

theorem evaluationRows_proper {z : ℂ} (h : ¬ fullEvaluation D B z) :
    evaluationRows D B z ≠ ⊤ := by
  intro he
  apply h
  intro j
  have hm : (fun i => if j = i then (1:ℂ) else 0) ∈ evaluationRows D B z := he ▸ Submodule.mem_top
  obtain ⟨L,hL,hj⟩ := hm
  exact ⟨L,extracts_of_eigen hL fun i => congrFun hj i⟩

theorem avoidRows_dense {ι : K →+* ℂ} (hι : Continuous ι) (j : Fin m) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, ¬fullEvaluation D B z) :
    Dense {r : Fin m → K | ∀ z ∈ Z, tilted ι j r ∉ evaluationRows D B z} := by
  let P := fun (z : Z) (r : Fin m → K) => tilted ι j r ∉ evaluationRows D B z
  have ho (z) : IsOpen {r | P z r} :=
    ((evaluationRows D B z).isClosed_of_finiteDimensional.preimage (tilted_continuous hι j)).isOpen_compl
  apply (dense_all ho (fun z => tilted_dense ι j (evaluationRows_proper D B (hZ z z.property)))).mono
  exact fun _ h z hz => h ⟨z,hz⟩

/-- Add a multiple of column j to each other column. -/
def rotate (b : Fin m → C(X,Vec K n)) (j : Fin m) (r : Fin m → K) (i : Fin m) :=
  if j = i then b j else b i + r i • b j

omit [CompactSpace X] in
@[simp] theorem rotate_zero (b : Fin m → C(X,Vec K n)) (j : Fin m) : rotate b j 0 = b := by
  funext i
  by_cases h : j = i <;> simp [rotate,h]
  exact zero_smul K (b j)

theorem continuous_rotate (b : Fin m → C(X,Vec K n)) (j : Fin m) :
    Continuous (rotate b j) := by
  apply continuous_pi
  intro i
  by_cases h : j = i
  · simp only [rotate,h,ite_true]; exact continuous_const
  · simp only [rotate,h,ite_false]
    exact continuous_const.add ((continuous_apply i).smul continuous_const)

theorem controllable_rotate {A : C(X,Mat K n n)} (b : Fin m → C(X,Vec K n)) (j : Fin m)
    (r : Fin m → K) (hc : Controllable A (ofColumns b)) :
    Controllable A (ofColumns (rotate b j r)) := by
  let B' := ofColumns (rotate b j r)
  have hm (i) : rotate b j r i ∈ krylov A B' := by
    have hh := column_mem A B' i
    rwa [show B' = _ from rfl,column_ofColumns] at hh
  have hj : b j ∈ krylov A B' := by simpa [rotate] using hm j
  apply controllable_of_columns A (ofColumns b) hc
  intro i
  rw [column_ofColumns]
  apply (krylov A B').le_topologicalClosure
  by_cases h : j = i
  · rwa [← h]
  · have hh := hm i
    rw [rotate, ite_eq_right h] at hh
    exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ (r i) hj)).mp hh

theorem no_extracts_rotate (ι : K →+* ℂ) (j : Fin m) (r : Fin m → K) (z : ℂ)
    (h : tilted ι j r ∉ evaluationRows D B z)
    (hc : Controllable D B) :
    ¬ ∃ L, Extracts D (ofColumns (rotate (column B) j (ι ∘ r))) j z L := by
  rintro ⟨L,hL⟩
  have hc' := controllable_rotate (column B) j (ι ∘ r) (by rwa [ofColumns_column] : Controllable D _)
  apply h
  refine ⟨L,hL.eigen hc',?_⟩
  funext i
  change L (column B i) = _
  have hj : L (column B j) = 1 := by simpa [rotate] using hL.column j
  by_cases he : j = i
  · simp [tilted,← he,hj]
  · have hh := hL.column i
    simp [rotate,he,map_add,map_smul,hj] at hh
    simp [tilted,he,eq_neg_of_add_eq_zero_left hh]

end Ensemble

