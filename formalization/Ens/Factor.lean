module

public import Ens.Moments

/-! Factorization through the third-power integrable data on a containing compact set. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff Real ComplexConjugate
variable {Q U : Set ℂ} {n q h j : ℕ} {f g : ℂ → ℂ} {R : ℝ}

theorem factor_dual {D E : Type} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : D →ₗ[ℂ] E) (B : D →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ x, ‖B x‖ ≤ C * ‖A x‖) : ∃ W : E →L[ℂ] ℂ, ∀ x, W (A x) = B x := by
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (x : A.range) : A (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  let L : StrongDual ℂ A.range := (B.comp s).mkContinuous C (fun x => by
    simpa only [LinearMap.comp_apply,he,Submodule.norm_coe] using h (s x))
  obtain ⟨W,hW,_⟩ := exists_extension_norm_eq A.range L
  refine ⟨W,fun x => ?_⟩
  rw [show W (A x) = B (s (A.rangeRestrict x)) from hW (A.rangeRestrict x)]
  have hh := h (s (A.rangeRestrict x) - x)
  rw [map_sub,map_sub,he,show (A.rangeRestrict x : E) = A x from rfl,
    sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

instance threeFact : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Three (T : Set ℂ) := Lp ℂ 3 (volume.restrict T)
abbrev ThreeDual (T : Set ℂ) := Three T →L[ℂ] ℂ
abbrev InThree (T : Set ℂ) (f : ℂ → ℂ) := MemLp f 3 (volume.restrict T)

def cube (T : Set ℂ) (f : ℂ → ℂ) : Three T :=
  if h : InThree T f then h.toLp f else 0

variable {T : Set ℂ}

theorem cube_eq (hf : InThree T f) : cube T f = hf.toLp f := by
  simp only [cube,dite_eq_left hf]

theorem cube_norm (hf : InThree T f) :
    ‖cube T f‖ = (eLpNorm f 3 (volume.restrict T)).toReal := by
  rw [cube_eq hf,Lp.norm_toLp]

theorem cube_add (hf : InThree T f) (hg : InThree T g) :
    cube T (f+g) = cube T f + cube T g := by
  rw [cube_eq (hf.add hg),cube_eq hf,cube_eq hg,hf.toLp_add hg]

theorem cube_sub (hf : InThree T f) (hg : InThree T g) :
    cube T (f-g) = cube T f - cube T g := by
  rw [cube_eq (hf.sub hg),cube_eq hf,cube_eq hg,hf.toLp_sub hg]

theorem cube_smul (hf : InThree T f) (a : ℂ) :
    cube T (a • f) = a • cube T f := by
  rw [cube_eq (hf.const_smul a),cube_eq hf,hf.toLp_const_smul]

theorem diffSpace_add {s : WithTop ℕ∞} (hf : ContDiff ℝ s f) (hg : ContDiff ℝ s g) :
    ContDiff ℝ s (f+g) := hf.add hg

def smoothSpace : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (f+g)
    exact diffSpace_add hf hg
  zero_mem' := (show ContDiff ℝ ∞ (0 : ℂ → ℂ) from contDiff_const)
  smul_mem' a f hf := (show ContDiff ℝ ∞ f from hf).const_smul a

theorem smDiff (f : smoothSpace) : ContDiff ℝ ∞ f.val := f.property

theorem dbJ_plus (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    dbJ n (f+g) = dbJ n f + dbJ n g := by
  have h := dbJ_minus (diffSpace_add hf hg) hg
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

def smoothMomentMap (Q : Set ℂ) (q : ℕ) : smoothSpace →ₗ[ℂ] Record Q q where
  toFun f := record Q q f
  map_add' f g := rec_add Q (smooth_nat (smDiff f) q) (smooth_nat (smDiff g) q)
  map_smul' a f := rec_smul Q (smooth_nat (smDiff f) q) a

def smoothThreeMap (hc : IsCompact T) (h : ℕ) : smoothSpace →ₗ[ℂ] Three T where
  toFun f := cube T (dbJ h f)
  map_add' f g := by
    change cube T (dbJ h (f.val + g.val)) = _
    rw [dbJ_plus (smooth_nat (smDiff f) _) (smooth_nat (smDiff g) _),
      cube_add (mem_on_compact (dbJ_inf (smDiff f) _).continuous.continuousOn hc _)
        (mem_on_compact (dbJ_inf (smDiff g) _).continuous.continuousOn hc _)]
  map_smul' a f := by
    change cube T (dbJ h (a • f.val)) = _
    rw [dbJ_const a (smooth_nat (smDiff f) _),
      cube_smul (mem_on_compact (dbJ_inf (smDiff f) _).continuous.continuousOn hc _) a]
    rfl


def Represents (h : ℕ) (L : RecDual Q q) (W : ThreeDual T) : Prop :=
  ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → W (cube T (dbJ h f)) = L (record Q q f)

theorem Moments.factor [CompactSpace Q] {L : RecDual Q q} (hL : Moments h L)
    (hq : q < h) (hR : 0 < R) (hQ : Q ⊆ ball 0 R) (hc : IsCompact T)
    (hT : closedBall 0 (R+2) ⊆ T) : ∃ W : ThreeDual T, Represents h L W := by
  obtain ⟨C,_,he⟩ := hL.estimate hq hR hQ hc hT
  obtain ⟨W,hW⟩ := factor_dual (C := C) (smoothThreeMap hc h)
    (L.toLinearMap.comp (smoothMomentMap Q q)) (by
      intro f
      change ‖L (record Q q f.val)‖ ≤ C * ‖cube T (dbJ _ f.val)‖
      rw [cube_norm (mem_on_compact (dbJ_inf (smDiff f) _).continuous.continuousOn hc _)]
      exact he f.val (smDiff f))
  exact ⟨W,fun f hf => hW ⟨f,hf⟩⟩

end Ensemble

