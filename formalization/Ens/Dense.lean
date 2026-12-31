module

public import Ens.Move

/-! Density of generating tuples by independent polynomial replacements. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

variable {X : Type u} [MetricSpace X] {n m : ℕ} {K : Type} [RCLike K]

variable [CompactSpace X]

theorem continuous_ofColumns :
    Continuous (ofColumns (X := X) (K := K) (n := n) (m := m)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_matrix
  intro i j
  exact (PiLp.continuous_apply 2 _ i).comp
    (((continuous_apply j).comp continuous_fst).eval continuous_snd)

theorem continuous_column :
    Continuous (column (X := X) (K := K) (n := n) (m := m)) := by
  apply continuous_pi
  intro j
  exact (actOn (n := n) (ContinuousMap.const X (EuclideanSpace.single j (1:K)))).continuous

/-- Compatibility of the column description with the chosen scalar embedding. -/
structure ColumnLift (A : C(X,Mat K n n)) (D : C(X,Mat ℂ n n))
    (ι : K →+* ℂ) (F : C(X,Vec K n) → C(X,Vec ℂ n)) (m : ℕ) : Prop where
  continuous : Continuous ι
  control : ∀ b : Fin m → C(X,Vec K n),
    Controllable A (ofColumns b) ↔ Controllable D (ofColumns (F ∘ b))
  poly : ∀ (b : Fin m → C(X,Vec K n)) (p : Fin m → Polynomial K),
    F (generate A (ofColumns b) p) = generate D (ofColumns (F ∘ b)) (fun i => (p i).map ι)
  tilt : ∀ (b : Fin m → C(X,Vec K n)) j r,
    F ∘ rotate b j r = rotate (F ∘ b) j (ι ∘ r)

theorem lift_complex (D : C(X, Mat ℂ n n)) (m : ℕ) :
    ColumnLift D D (RingHom.id ℂ) id m := by
  exact ⟨continuous_id,fun _ => Iff.rfl,fun _ _ => by simp [Polynomial.map_id],fun _ _ _ => rfl⟩

theorem lift_real (A : C(X, Mat ℝ n n)) (m : ℕ) :
    ColumnLift A (cmatrix A) Complex.ofRealHom complexProfile m := by
  refine ⟨Complex.continuous_ofReal, ?_, ?_, ?_⟩
  · exact fun b => (controllable_cmatrix_iff A (ofColumns b)).symm
  · exact fun b p => complexProfile_generate A (ofColumns b) p
  · intro b j r
    funext i
    by_cases he : j = i
    · simp [rotate,he]
    · simp only [rotate,he,ite_false,Function.comp_apply,map_add,map_smul]
      exact congrArg (complexProfile (b i) + ·) (Complex.coe_smul (r i) (complexProfile (b j))).symm

variable {A : C(X,Mat K n n)} {D : C(X,Mat ℂ n n)} {ι : K →+* ℂ}
    {F : C(X,Vec K n) → C(X,Vec ℂ n)}

theorem rotate_change (hl : ColumnLift A D ι F m)
    (b : Fin m → C(X,Vec K n)) (hc : Controllable A (ofColumns b))
    (j : Fin m) (p : Fin m → Polynomial K) (hp : p j ≠ 0) (r : Fin m → K)
    (hr : ∀ z ∈ ((p j).map ι).roots,
      tilted ι j r ∉ evaluationRows D (ofColumns (F ∘ b)) z) :
    Controllable A (ofColumns (Function.update (rotate b j r) j
      (generate A (ofColumns (rotate b j r)) p))) := by
  have ht := (hl.control _).mp (controllable_rotate b j r hc)
  rw [hl.control, Function.comp_update, hl.poly]
  apply controllable_change ht (p := fun i => (p i).map ι) (j := j)
  · rw [column_ofColumns,Function.update_self]
  · intro i hi; rw [column_ofColumns,column_ofColumns,Function.update_of_ne hi]
  · exact (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  · intro z hz
    have hh := no_extracts_rotate _ _ ι j r z (hr z hz) ((hl.control b).mp hc)
    rwa [column_ofColumns, ← hl.tilt] at hh

theorem dense_with_lift (hl : ColumnLift A D ι F m)
    (h : ∃ B : C(X, Mat K n m), Controllable A B)
    (hm : ∀ U : C(X,Mat ℂ n m), Controllable D U → Fin m → MovesRoots D U ι) :
    Dense {B : C(X, Mat K n m) | Controllable A B} := by
  let S := {b : Fin m → C(X,Vec K n) | Controllable A (ofColumns b)}
  obtain ⟨B,hB⟩ := h
  have hs : S.Nonempty := ⟨column B,by simpa [S] using hB⟩
  suffices hd : Dense S by
    have hsur : Function.Surjective (ofColumns (X := X) (K := K) (n := n) (m := m)) :=
      fun b => ⟨column b, ofColumns_column b⟩
    exact (hsur.denseRange.dense_image continuous_ofColumns hd).mono (by
      rintro _ ⟨b,hb,rfl⟩; exact hb)
  apply dense_of_updates S hs
  intro b hb j f
  have hmov := hm _ ((hl.control b).mp hb) j
  have hd := generic_poly_dense A (ofColumns b) hl.continuous hb hmov j
  have hc : Continuous (Function.update b j) :=
    (continuous_update (A := fun _ => C(X,Vec K n)) j).comp ((continuous_const (y := b)).prodMk continuous_id)
  refine transfer_closure hc ?_ (hd f)
  rintro _ ⟨p,rfl,hp,hZ⟩
  have hr := avoidRows_dense D (ofColumns (F ∘ b)) hl.continuous j
    ((p j).map ι).roots.toFinset (fun z hz => hZ z (Multiset.mem_toFinset.mp hz))
  let G := fun r => Function.update (rotate b j r) j (generate A (ofColumns (rotate b j r)) p)
  have hG : Continuous G := (continuous_update j).comp
    ((continuous_rotate b j).prodMk ((continuous_generate_columns A p).comp (continuous_rotate b j)))
  have he : G 0 = Function.update b j (generate A (ofColumns b) p) := by simp [G]
  rw [← he]
  refine transfer_closure hG (fun r hr => subset_closure ?_) (hr 0)
  exact rotate_change hl b hb j p hp r fun z hz => hr z (Multiset.mem_toFinset.mpr hz)

theorem dense_good_complex (D : C(X,Mat ℂ n n)) (hm : 0 < m) (h : minInputs D ≤ m) :
    Dense {U : C(X,Mat ℂ n m) | Controllable D U} :=
  dense_with_lift (lift_complex D m) ((minInputs_le_iff D hm).mp h) fun U => movesRoots_complex D U

theorem dense_good_real (A : C(X,Mat ℝ n n)) (hm : 0 < m) (h : minInputs A ≤ m)
    (hn : NoRealInterval Complex.ofRealHom A m) :
    Dense {U : C(X,Mat ℝ n m) | Controllable A U} :=
  dense_with_lift (lift_real A m) ((minInputs_le_iff A hm).mp h)
    fun _ hc j => movesRoots_real _ _ (cmatrix_apply A) hc j hn

end Ensemble

