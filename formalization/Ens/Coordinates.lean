module

public import Ens.StateDimension
public import Ens.Relation
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth spectral coordinates on an open parameter patch. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Module
variable {s : ℕ} {U : Set (Vec ℝ 2)}

/-- A finite-to-one smooth function of two real variables has a smooth local
section over a nonempty open set. Use the area theorem to find a regular point. -/
theorem smooth_section (ho : IsOpen U) (hu : U.Nonempty)
    {f : Vec ℝ 2 → ℂ} (hs : 0 < s) (hf : ContDiffOn ℝ s f U)
    (hfin : ∀ z, {x ∈ U | f x = z}.Finite) :
    ∃ (V : Set ℂ) (g : ℂ → Vec ℝ 2), IsOpen V ∧ V.Nonempty ∧ ContDiffOn ℝ s g V ∧
      MapsTo g V U ∧ ∀ z ∈ V, f (g z) = z := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨R,hR,hRU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  let C := closedBall a R
  let F : C(C,ℂ) := ⟨C.domRestrict f, continuousOn_iff_continuous_domRestrict.mp
    (hf.continuousOn.mono hRU)⟩
  have hfi (z) : {x | F x = z}.Finite :=
    ((hfin z).preimage (Subtype.val_injective.injOn)).subset fun x hx => ⟨hRU x.property,hx⟩
  have hint := (finite_to_one_dimension hR le_rfl F hfi).2
  let e : ℂ ≃L[ℝ] Vec ℝ 2 := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Complex.finrank_real_complex,finrank_euclideanSpace_fin])
  let G := e ∘ f
  have hg : ContDiffOn ℝ s G U := e.contDiff.comp_contDiffOn hf
  have hs' : (s : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hs.ne'
  have hd (x) (hx : x ∈ U) := (hg.contDiffAt (ho.mem_nhds hx)).differentiableAt hs'
  have hh : ∃ x ∈ U, (fderiv ℝ G x).det ≠ 0 := by
    by_contra! h
    have hz := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) h
    have hy := (e.isOpenMap _ isOpen_interior).measure_pos volume (hint.image e)
    have hsub : e '' interior (range F) ⊆ G '' U := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,rfl⟩ := interior_subset hz
      exact ⟨x,hRU x.property,rfl⟩
    exact (ne_of_gt (hy.trans_le (measure_mono hsub))) hz
  obtain ⟨x,hx,hdet⟩ := hh
  let L := (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ G x).toLinearMap)
    (isUnit_iff_ne_zero.mpr hdet)).toContinuousLinearEquiv
  have hL : HasFDerivAt G (L : _ →L[ℝ] _) x := by
    have he : (L : _ →L[ℝ] _) = fderiv ℝ G x := ContinuousLinearMap.ext fun v =>
      LinearMap.equivOfIsUnitDet_apply _ _
    rw [he]
    exact (hd x hx).hasFDerivAt
  have hxg := hg.contDiffAt (ho.mem_nhds hx)
  let p := hxg.toOpenPartialHomeomorph G hL hs'
  have hp : ContDiffAt ℝ s p.symm (G x) := hxg.to_localInverse hL hs'
  have hpx : G x ∈ p.target := hxg.image_mem_toOpenPartialHomeomorph_target hL hs'
  have hpx' : p.symm (G x) = x := hxg.localInverse_apply_image hL hs'
  have hxU := hp.continuousAt.preimage_mem_nhds (ho.mem_nhds (show p.symm (G x) ∈ U by rw [hpx']; exact hx))
  obtain ⟨T,hT,hTo,hTx⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem (p.open_target.mem_nhds hpx)
    (Filter.inter_mem hxU (hp.eventually (by simp))))
  refine ⟨e ⁻¹' T,p.symm ∘ e,hTo.preimage e.continuous,⟨f x,hTx⟩,
    fun z hz => (ContDiffAt.comp z (show ContDiffAt ℝ s p.symm (e z) from (hT hz).2.2)
      e.contDiff.contDiffAt).contDiffWithinAt,fun z hz => (hT hz).2.1,
    fun z hz => e.injective (p.right_inv (hT hz).1)⟩


variable {n m : ℕ} {S : Set (Vec ℝ 2)} {α : ℝ} {K : Type} [RCLike K]

theorem mat_smooth_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {b : E → Mat K n m} {t : WithTop ℕ∞} :
    ContDiffOn ℝ t b T ↔ ∀ i j, ContDiffOn ℝ t (fun x => b x i j) T := by
  constructor
  · intro h i j
    exact ((Matrix.entryLinearMap ℝ K i j (m := Fin n) (n := Fin m)).toContinuousLinearMap.contDiff).comp_contDiffOn h
  · intro h
    let L : (Fin n → Fin m → K) →ₗ[ℝ] Mat K n m := (Matrix.ofLinearEquiv ℝ).toLinearMap
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (f := fun x i j => b x i j)
      (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (h i))

def SmoothExtension (s : ℕ) (A : C(S, Mat K n m)) : Prop :=
  ∃ g : Vec ℝ 2 → Mat K n m, (∀ x : S, g x = A x) ∧ ContDiffOn ℝ s g (interior S)

theorem smooth_extension {A : C(S, Mat K n m)} (h : Regular S s α A) :
    SmoothExtension s A := by
  obtain ⟨_,_,hU,g,hg,hg',_⟩ := h
  exact ⟨g,hg,hg'.mono (interior_subset.trans hU)⟩

theorem smooth_extension_real {A : C(S, Mat ℝ n m)} (h : Regular S s α A) :
    SmoothExtension s (cmatrix A) := by
  obtain ⟨g,hg,hg'⟩ := smooth_extension h
  refine ⟨fun x => (g x).map Complex.ofReal,fun x => by change (g x).map _ = _; rw [hg]; rfl,
    mat_smooth_iff.mpr fun i j => ?_⟩
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (mat_smooth_iff.mp hg' i j)

theorem local_coordinates (hS : IsCompact S) (hi : (interior S).Nonempty) (hn : 0 < n)
    (hs : 0 < s) {D : C(S,Mat ℂ n n)} {B : C(S,Mat ℂ n m)}
    (hc : Controllable D B) (hD : SmoothExtension s D) (hB : SmoothExtension s B) :
    ∃ (V : Set ℂ) (g : ℂ → S) (D' : ℂ → Mat ℂ n n) (B' : ℂ → Mat ℂ n m),
      IsOpen V ∧ V.Nonempty ∧ ContinuousOn g V ∧ InjOn g V ∧
      ContDiffOn ℝ s D' V ∧ ContDiffOn ℝ s B' V ∧
      ∀ z ∈ V, D' z = D (g z) ∧ B' z = B (g z) ∧ (D (g z)).charpoly.IsRoot z := by
  have _ := isCompact_iff_compactSpace.mp hS
  obtain ⟨P,hP⟩ := choose_branch hS hi D isClosed_univ (fun x => complex_root hn (D x))
  obtain ⟨d,hd,hd'⟩ := hD
  obtain ⟨b,hb,hb'⟩ := hB
  let T := interior (Subtype.val '' (D ⁻¹' P.domain))
  have hT : T ⊆ interior S := interior_mono (image_subset_iff.mpr fun x _ => x.property)
  have hmem (x) (hx : x ∈ T) : d x ∈ P.domain := by
    obtain ⟨y,hy,rfl⟩ := interior_subset hx
    rw [hd]
    exact hy
  let f := P.branch ∘ d
  have hf : ContDiffOn ℝ s f T := by
    intro x hx
    exact ((P.smooth _ (hmem x hx)).of_le (le_top : (s : WithTop ℕ∞) ≤ ⊤)
      |>.comp x (hd'.contDiffAt (isOpen_interior.mem_nhds (hT hx)))).contDiffWithinAt
  have hfin (z) : {x ∈ T | f x = z}.Finite := by
    apply ((finite_char_roots hc z).image Subtype.val).subset
    rintro x ⟨hx,rfl⟩
    refine ⟨⟨x,interior_subset (hT hx)⟩,?_,rfl⟩
    change (D _).charpoly.IsRoot _
    rw [← hd]
    exact P.root _ (hmem x hx)
  obtain ⟨V,g,hVo,hVn,hg,hgT,hfg⟩ := smooth_section isOpen_interior hP hs hf hfin
  let a : S := ⟨hi.choose,interior_subset hi.choose_spec⟩
  let r (z : ℂ) : S := if h : g z ∈ S then ⟨g z,h⟩ else a
  have hr (z) (hz : z ∈ V) : (r z).val = g z := by
    simp only [r,dite_eq_left (interior_subset (hT (hgT hz)))]
  refine ⟨V,r,d ∘ g,b ∘ g,hVo,hVn,?_,?_,hd'.comp hg (fun _ hz => hT (hgT hz)),hb'.comp hg (fun _ hz => hT (hgT hz)),
    fun z hz => ?_⟩
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hg.continuousOn.congr hr)
  · intro y hy z hz e
    have h := congrArg (fun x : S => f x) e
    simpa only [hr y hy,hr z hz,hfg y hy,hfg z hz] using h
  · simp only [Function.comp_apply,← hd,← hb,hr z hz,true_and]
    have hh : (d (g z)).charpoly.IsRoot (f (g z)) := P.root _ (hmem (g z) (hgT hz))
    rw [hfg z hz] at hh
    exact hh

end Ensemble

