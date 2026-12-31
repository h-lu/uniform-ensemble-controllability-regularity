module

public import Ens.JetInv

/-! Feasibility of small changes of the columns, with continuous exact repair on a neighborhood. -/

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

variable [CompactSpace X] {K : Type} [RCLike K] {ι : K →+* ℂ} {A : C(X,Mat K n n)}
  {B : Tuple X n m} {ℓ : ProfileDual X n} {f g : C(X,V n)}

variable {u v : Col L m} {c : Jet L} {i : Fin m}

theorem slice_approx (h : Setting D Γ ρ L m) (hf : f ∈ slice D Γ z L)
    {U : Set C(X,V n)} (hu : U ∈ 𝓝 f) :
    ∃ g ∈ U, ∀ᶠ w in 𝓝 z, g ∈ slice D Γ w L := by
  let S := Γ ∩ (Prod.snd ⁻¹' {z})
  have hs : IsCompact S := h.compact.inter_right (isClosed_singleton.preimage continuous_snd)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hu
  have h0 : OnGraph D S L f := by
    rintro y w ⟨hy,hw⟩
    change w = z at hw
    subst w
    exact hf y hy
  obtain ⟨g,hg,W,hw,hW,hg'⟩ := vanish_approx (inter_subset_left.trans h.sub) hs h.enough he h0
  refine ⟨g,hε (mem_ball.mpr (by rwa [dist_eq_norm])),?_⟩
  have ho := over_open h.compact continuous_snd (P := fun p => p ∈ W) hw
  have hx : ∀ p ∈ Γ, Prod.snd p = z → p ∈ W := fun _ hp e => hW ⟨hp,e⟩
  filter_upwards [ho.mem_nhds hx] with w h' y hy
  exact hg' _ _ ⟨h.sub hy,h' _ hy rfl⟩

scoped instance tupleNormStar : NormedStarGroup (Tuple X n m) where
  norm_star_le B := (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr fun j =>
    (norm_star (B j)).trans_le (norm_le_pi_norm B j)

variable [NeZero L]

def Choice (D : C(X,Square n)) (Γ : Set (X × ℂ)) (B : Tuple X n m)
    (ε : ℝ) (z : ℂ) (u : Col L m) :=
  lead u ≠ 0 ∧ ∃ A : Tuple X n m, dist A B < ε ∧ appJ D z A u ∈ slice D Γ z L

theorem Choice.mono (h : Choice D Γ B ε z u) (he : ε ≤ δ) : Choice D Γ B δ z u := by
  obtain ⟨hu,A,hA,h⟩ := h
  exact ⟨hu,A,hA.trans_le he,h⟩

theorem Choice.reflect (h : Choice D Γ B ε z u) (hs : Setting D Γ ρ L m)
    (hB : Fixed ρ _ B) (hr : ρ) : Choice D Γ B ε (conj z) (star u) := by
  obtain ⟨hu,A,hA,h⟩ := h
  refine ⟨by rw [lead_star]; simpa using hu,star A,?_,?_⟩
  · rwa [← hB hr,dist_star_star A B]
  rw [← star_appJ hs.drift hr]
  exact star_slice hs.drift hs.sym hr h

theorem Choice.scale (h : Choice D Γ B ε z u) {a : ℂ} (ha : a ≠ 0) :
    Choice D Γ B ε z (a • u) := by
  obtain ⟨hu,A,hA,h⟩ := h
  exact ⟨by rw [map_smul]; exact smul_ne_zero ha hu,A,hA,
    by rw [map_smul]; exact Submodule.smul_mem _ _ h⟩

theorem Choice.local_solution (h : Choice D Γ B ε z u) (hs : Setting D Γ ρ L m) :
    ∃ (S : Set (ℂ × Col L m)) (F : ℂ × Col L m → Tuple X n m),
      IsOpen S ∧ (z,u) ∈ S ∧ ContinuousOn F S ∧ ∀ p ∈ S,
        lead p.2 ≠ 0 ∧ dist (F p) B < ε ∧ appJ D p.1 (F p) p.2 ∈ slice D Γ p.1 L := by
  obtain ⟨hu,A,hA,h⟩ := h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  let V₀ := {v : Col L m | lead v j ≠ 0}
  have hv : IsOpen V₀ := isOpen_ne_fun
    ((continuous_apply j).comp lead.continuous_of_finiteDimensional) continuous_const
  let g₀ := appJ D z A u
  have aux : ∀ᶠ g in 𝓝 g₀, dist (repair D z j A u g) B < ε := by
    have hc : Continuous fun g : C(X,V n) => repair D z j A u g := by
      rw [← continuousOn_univ]
      exact repair_cont D continuousOn_const continuousOn_const continuousOn_const
        continuousOn_id fun _ _ => hj
    exact (isOpen_lt (hc.dist continuous_const) continuous_const).mem_nhds
      (by simpa only [mem_ofPred_eq,g₀,repair_self] using hA)
  obtain ⟨g,hg,hg'⟩ := slice_approx hs h (show {g | dist (repair D z j A u g) B < ε} ∈ 𝓝 g₀ from aux)
  let F (p : ℂ × Col L m) := repair D p.1 j A p.2 g
  have hc : ContinuousOn F (Prod.snd ⁻¹' V₀) := repair_cont D continuous_fst.continuousOn
    continuousOn_const continuous_snd.continuousOn continuousOn_const (fun _ h => h)
  have hn : Prod.snd ⁻¹' V₀ ∈ 𝓝 (z,u) := (hv.preimage continuous_snd).mem_nhds hj
  have h1 := ((hc.continuousAt hn).dist (continuousAt_const (y := B))).eventually (gt_mem_nhds hg)
  have h2 : ∀ᶠ p : ℂ × Col L m in 𝓝 (z,u), g ∈ slice D Γ p.1 L :=
    (continuous_fst (X := ℂ) (Y := Col L m)).continuousAt (x := (z,u)) |>.eventually hg'
  obtain ⟨S,hS,hso,hp⟩ := _root_.mem_nhds_iff.mp (inter_mem hn (h1.and h2))
  refine ⟨S,F,hso,hp,hc.mono (fun _ h => (hS h).1),fun p h => ?_⟩
  have hi : lead p.2 j ≠ 0 := (hS h).1
  exact ⟨fun he => hi (congrFun he j),(hS h).2.1,repaired hi (hS h).2.2 A⟩

theorem choice_open (h : Setting D Γ ρ L m) (B : Tuple X n m) (ε) :
    IsOpen {p : ℂ × Col L m | Choice D Γ B ε p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨z,u⟩ hp
  obtain ⟨S,F,hs,hz,_,h⟩ := Choice.local_solution hp h
  exact mem_of_superset (hs.mem_nhds hz) fun p h' => ⟨(h p h').1,F p,(h p h').2⟩


omit [NeZero L] [CompactSpace X] in
theorem appJ_real (D : C(X,Square n)) (z) (B : Tuple X n m) (u : Col L m) (a : ℝ) :
    appJ D z (a • B) u = a • appJ D z B u := by
  rw [← Complex.coe_smul a B,appJ_scale,Complex.coe_smul a (appJ D z B u)]

omit [NeZero L] [CompactSpace X] in
theorem convex_solution (D : C(X,Square n)) (Γ) (z) (u : Col L m) :
    Convex ℝ {A : Tuple X n m | appJ D z A u ∈ slice D Γ z L} := by
  intro A ha B hb a b _ _ _
  change appJ D z (a • A + b • B) u ∈ slice D Γ z L
  rw [appJ_plus,appJ_real,appJ_real]
  exact Submodule.add_mem _ (Submodule.smul_of_tower_mem _ a ha) (Submodule.smul_of_tower_mem _ b hb)


theorem local_select_on {Y T E : Type*} [MetricSpace Y] [ParacompactSpace Y] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E} {Z : Set Y} {P : Y → T}
    {R : T → E → Prop} (hc : ∀ t, Convex ℝ {a | R t a}) (hk : IsClosed Z)
    (hp : Continuous P) (he : 0 < ε)
    (h : ∀ y ∈ Z, ∃ (V : Set T) (F : T → E), IsOpen V ∧ P y ∈ V ∧ ContinuousOn F V ∧
      ∀ t ∈ V, dist (F t) B < ε ∧ R t (F t)) :
    ∃ A : C(Y,E), (∀ y, dist (A y) B < ε) ∧ ∀ y ∈ Z, R (P y) (A y) := by
  let S (y : Y) := ball B ε ∩ {A | y ∈ Z → R (P y) A}
  have hc' (y) : Convex ℝ (S y) := by
    apply (convex_ball _ _).inter
    intro C hC A hA a b ha hb he hy
    exact hc (P y) (hC hy) (hA hy) ha hb he
  obtain ⟨A,hA⟩ := exists_continuous_forall_mem_convex_of_local hc' (fun y => by
    by_cases hy : y ∈ Z
    · obtain ⟨V,F,hv,hv',hf,hf'⟩ := h y hy
      refine ⟨P ⁻¹' V,(hv.preimage hp).mem_nhds hv',F ∘ P,hf.comp hp.continuousOn (fun _ h => h),
        fun x hx => ⟨(hf' _ hx).1,fun _ => (hf' _ hx).2⟩⟩
    exact ⟨Zᶜ,hk.isOpen_compl.mem_nhds hy,fun _ => B,continuousOn_const,
      fun _ hx => ⟨mem_ball_self he,fun hy => (hx hy).elim⟩⟩)
  exact ⟨A,fun y => (hA y).1,fun y hy => (hA y).2 hy⟩

theorem solve_choices {Y : Type*} [MetricSpace Y] [ParacompactSpace Y] {Z : Set Y} (hs : Setting D Γ ρ L m)
    {p : Y → ℂ} {U : Y → Col L m} (hk : IsClosed Z) (hp : Continuous p) (hu : Continuous U)
    (he : 0 < ε) (h : ∀ y ∈ Z, Choice D Γ B ε (p y) (U y)) :
    ∃ A : C(Y,Tuple X n m), (∀ y, dist (A y) B < ε) ∧
      ∀ y ∈ Z, appJ D (p y) (A y) (U y) ∈ slice D Γ (p y) L := by
  refine local_select_on (E := Tuple X n m)
    (R := fun t : ℂ × Col L m => fun A => appJ D t.1 A t.2 ∈ slice D Γ t.1 L)
    (fun t => convex_solution D Γ t.1 t.2) hk (hp.prodMk hu) he fun y hy => ?_
  obtain ⟨V,F,hv,hv',hf,hf'⟩ := (h y hy).local_solution hs
  exact ⟨V,F,hv,hv',hf,fun p h => (hf' p h).2⟩

end Primary
end Ensemble
