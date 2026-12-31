module

public import Ens.Adjoin
public import Ens.LowerD

/-! One polynomial vector controls every component of the jet on Q. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {Q : Set ℂ} {s q d m : ℕ} {α : ℝ} {b : Fin d → Fin m → ℝ → ℝ}
  {A : ℂ → Mat ℂ d m}

theorem JetSpan.approx [CompactSpace Q] (hb : JetSpan Q q b)
    (hs : ∀ i j, ContDiff ℝ q (vertical (b i j)))
    {f : Fin d → ℂ → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Fin m → Polynomial ℂ, ∀ i, ‖record Q q (rowVal (b i) P) - record Q q (f i)‖ < δ := by
  let E := Fin d → Record Q q
  let G (j : Fin m) : Polynomial ℂ →ₗ[ℂ] E :=
    LinearMap.pi fun i => recColumn Q (hs i j)
  let X : E := fun i => record Q q (f i)
  have hdual (L : E →L[ℂ] ℂ) (hL : ∀ j p, L (G j p) = 0) : L X = 0 := by
    let D (i : Fin d) := L.comp (ContinuousLinearMap.single ℂ (fun _ => Record Q q) i)
    have he (x : E) : ∑ i, D i (x i) = L x := by
      change ∑ i, L (Pi.single i (x i)) = L x
      rw [← map_sum,Finset.univ_sum_single]
    have h0 (j P) : ∑ i, D i (record Q q (vertical (b i j) * ev P)) = 0 :=
      (he (G j P)).trans (hL j P)
    rw [← he X]
    exact Finset.sum_eq_zero fun i _ => hb D h0 i _ (hf i)
  obtain ⟨P,hP⟩ := approx_sum_of_dual G hdual hδ
  refine ⟨P,fun i => ?_⟩
  have h1 := (norm_le_pi_norm ((∑ j, G j (P j)) - X) i).trans_lt hP
  rw [Pi.sub_apply,Finset.sum_apply] at h1
  unfold rowVal
  rw [rec_sum Q (F := fun j => vertical (b i j) * ev (P j))
    (fun j => (hs i j).mul (smooth_nat (ev_smooth (P j)) q))]
  exact h1

def JetApprox (Q : Set ℂ) (q : ℕ) (A : ℂ → Mat ℂ d m) : Prop :=
  ContDiff ℝ q A ∧ ∀ f : ℂ → Vec ℂ d, ContDiff ℝ ∞ f → ∀ δ : ℝ, 0 < δ →
    ∃ P : Fin m → Polynomial ℂ, ∀ (j : Fin (q+1)) (v : Directions j.val), ∀ z ∈ Q,
      ‖realPartial v (productProfile A P) z - realPartial v f z‖ < δ

def upright (G : ℝ → Mat ℝ d m) (z : ℂ) := (G z.im).map Complex.ofReal

def vertArray (b : Fin d → Fin m → ℝ → ℝ) (y : ℝ) : Mat ℝ d m :=
  Matrix.of fun i j => b i j y

theorem component_val (P : Fin m → Polynomial ℂ) (i : Fin d) :
    (fun z => productProfile (upright (vertArray b)) P z i) = rowVal (b i) P := by
  funext z
  change ∑ j, vertical (b i j) z * ev (P j) z = _
  simp [rowVal]

theorem jetApprox_exists (hc : IsCompact Q) (ha : α ∈ Icc (0:ℝ) 1) (hq : q ≤ s)
    (hm : columnCount d s q α ≤ m) :
    ∃ G : ℝ → Mat ℝ d m, Regular Q s α (Q.domRestrict (upright G)) ∧
      JetApprox Q q (upright G) := by
  let _ := isCompact_iff_compactSpace.mp hc
  obtain ⟨b,hr,hb⟩ := jetSpan_exists hc ha hq hm
  let A := upright (vertArray b)
  have hA : HClass s α A := hClass_matrix ha fun i j => (hr i j).vertical
  have hA' := (hA.mono hq).smooth
  refine ⟨vertArray b,hA.regular Q,hA',?_⟩
  intro f hf δ hδ
  let D : (Fin d → ℂ) ≃L[ℝ] Vec ℂ d := (PiLp.continuousLinearEquiv 2 ℝ _).symm
  let K := ‖D.toContinuousLinearMap‖
  have hK : 0 ≤ K := norm_nonneg D.toContinuousLinearMap
  let ε := δ / (K+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : K*ε < δ := by
    have hx : ε * (K+1) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let L (i : Fin d) : Vec ℂ d →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  obtain ⟨P,hP⟩ := hb.approx (fun i j => ((hr i j).vertical.mono hq).smooth)
    (f := fun i => L i ∘ f) (fun i => (L i).contDiff.comp hf) he
  have hp : ContDiff ℝ q (productProfile A P) :=
    contDiffOn_univ.mp (profile_smooth isOpen_univ hA'.contDiffOn P)
  refine ⟨P,fun j v z hz => ?_⟩
  let w := realPartial v (productProfile A P) z - realPartial v f z
  have h1 : ‖D.symm w‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg he.le).mpr fun i => ?_
    have h2 := (record_norm_eval _ j v (⟨z,hz⟩ : Q)).trans_lt (hP i)
    have heq : L i ∘ productProfile A P = rowVal (b i) P := component_val P i
    have hj := Nat.le_of_lt_succ j.isLt
    have hf' := smooth_nat hf q
    rw [← heq,Pi.sub_apply,Pi.sub_apply,ContinuousMap.sub_apply,
      rec_apply ((L i).contDiff.comp hp),rec_apply ((L i).contDiff.comp hf'),
      partial_post _ hp.contDiffAt hj,partial_post _ hf'.contDiffAt hj] at h2
    change ‖L i w‖ ≤ ε
    rw [show w = _ - _ from rfl,map_sub]
    exact h2.le
  change ‖w‖ < δ
  calc
    _ = ‖D.toContinuousLinearMap (D.symm w)‖ := by simp
    _ ≤ K * ‖D.symm w‖ := D.toContinuousLinearMap.le_opNorm _
    _ ≤ K * ε := mul_le_mul_of_nonneg_left h1 hK
    _ < δ := he'

end Ensemble

