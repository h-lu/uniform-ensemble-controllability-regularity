module

public import Ens.PoleError
public import Mathlib.Analysis.Convex.Integral

/-! Integrating approximation bounds without any selection of the exterior branches. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology OAI.CrouzeixHilbert
open scoped ComplexConjugate Real
variable {K : Set ℂ} [CompactSpace K] {a b c w z : ℂ} {δ : ℝ}

def coneP (K : Set ℂ) [CompactSpace K] : Set (C(K,ℂ) × C(K,ℝ)) :=
  {p | ∃ P ∈ polyAlg K, ∀ z : K, ‖p.1 z - P z‖ ≤ p.2 z}

theorem alg_real_smul {P : C(K,ℂ)} (hP : P ∈ polyAlg K) (a : ℝ) :
    a • P ∈ polyAlg K := by
  have he : a • P = (a:ℂ) • P := by ext z : 1; simp
  rw [he]
  exact (polyAlg K).smul_mem hP _

theorem coneP_smul {p : C(K,ℂ) × C(K,ℝ)} (hp : p ∈ coneP K) {a : ℝ} (ha : 0 ≤ a) :
    a • p ∈ coneP K := by
  obtain ⟨P,hP,h⟩ := hp
  refine ⟨a • P,alg_real_smul hP _,fun z => ?_⟩
  change ‖a • p.1 z - a • P z‖ ≤ a * p.2 z
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (h z) ha

theorem coneP_convex (K : Set ℂ) [CompactSpace K] : Convex ℝ (coneP K) := by
  intro x hx y hy a b ha hb _
  obtain ⟨P,hP,h⟩ := coneP_smul hx ha
  obtain ⟨Q,hQ,k⟩ := coneP_smul hy hb
  refine ⟨P+Q,(polyAlg K).add_mem hP hQ,fun z => ?_⟩
  change ‖(a • x).1 z + (b • y).1 z - (P z + Q z)‖ ≤ (a • x).2 z + (b • y).2 z
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (h z) (k z))

theorem coneP_est {f : C(K,ℂ)} {g : C(K,ℝ)} (h : (f,g) ∈ closure (coneP K)) :
    infDist f (polyAlg K) ≤ ‖g‖ := by
  suffices closure (coneP K) ⊆
      {p : C(K,ℂ) × C(K,ℝ) | infDist p.1 (polyAlg K) ≤ ‖p.2‖} from @this (f,g) h
  refine closure_minimal ?_ (isClosed_le ((continuous_infDist_pt _).comp continuous_fst)
    continuous_snd.norm)
  rintro p ⟨P,hP,h⟩
  change infDist p.1 (polyAlg K) ≤ ‖p.2‖
  refine (infDist_le_dist_of_mem (x := p.1) (s := (polyAlg K : Set C(K,ℂ))) hP).trans ?_
  rw [dist_eq_norm,ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun z => (h z).trans ((le_abs_self _).trans (p.2.norm_coe_le_norm z))

theorem coneP_integral {T : Set ℂ} {F : ℂ → C(K,ℂ)} {G : ℂ → C(K,ℝ)}
    (ht : volume T ≠ 0) (ht' : volume T ≠ ⊤) (hF : IntegrableOn F T)
    (hG : IntegrableOn G T) (h : ∀ w, (F w,G w) ∈ coneP K) :
    infDist (∫ w in T, F w) (polyAlg K) ≤ ‖∫ w in T, G w‖ := by
  let a := volume.real T
  let f := fun w => a • (F w,G w)
  have hh := (coneP_convex K).set_average_mem_closure (f := f) ht ht'
    (ae_of_all _ fun w => coneP_smul (h w) measureReal_nonneg) ((hF.prodMk hG).smul a)
  have ha : a ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨ht,ht'⟩
  unfold f at hh
  rw [setAverage_eq,integral_smul,inv_smul_smul₀ ha,integral_pair hF hG] at hh
  exact coneP_est hh

end Ensemble

