module

public import Ens.ColumnReg

/-! The common columns in both cases of (9.2). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Complex Filter Topology
open scoped ContDiff
variable {T S : Set ℂ} {E : Set ℝ} {f g : ℂ → ℂ} {w : ℝ → ℝ}

variable {n j k q s : ℕ} {a b : ℝ → ℝ} {u : Three T} {Q : Set ℂ}

variable {h e d : ℕ} {t : ℝ} {L : RecDual Q q} {W : ThreeDual T}

open scoped Real
variable {r α : ℝ} {c : ℕ → ℝ} {m : ℕ}

variable {γ : ℝ} {l : ℕ}

theorem act_multThree (hc : IsCompact T) (hg : Continuous g) (u : Three T)
    (P : Polynomial ℂ) :
    actThree hc (multThree hc hg u) P = multThree hc hg (actThree hc u P) := by
  unfold actThree
  have hm {g : ℂ → ℂ} (hg : Continuous g) : multThree hc hg u = cube T (⇑u * g) := rfl
  rw [hm hg,hm (ev_entire P).continuous,multThree_cube hc _ (inThree_mul hc (Lp.memLp _) hg),
    multThree_cube hc _ (inThree_mul hc (Lp.memLp _) (ev_entire P).continuous),mul_right_comm]

def Separates (Q T : Set ℂ) (q h : ℕ) (c : Fin d → Fin l → ℝ → ℝ) : Prop :=
  ∀ (L : Fin d → RecDual Q q) (W : Fin d → ThreeDual T),
    (∀ i, Represents h (L i) (W i)) →
    (∀ j P, ∑ i, L i (record Q q (vertical (c i j) * ev P)) = 0) →
    ∀ f, ContDiff ℝ ∞ f → ∀ i, W i (cube T f) = 0

theorem separates_lifts [CompactSpace Q] (hc : IsCompact T) (hr : Rate r γ)
    {c : Fin d → Fin l → ℝ → ℝ} (he : m+1+q ≤ h)
    (u : Fin l → Three T)
    (hu : ∀ W : ThreeDual T, (∀ j P, W (actThree hc (u j) P) = 0) →
      ∀ f, Continuous f → W (cube T f) = 0)
    (hL : ∀ i j, Lifted h (multThree hc (vertical_cont (share_cont hr i m)) (u j)) (c i j)) :
    Separates Q T q h c := by
  intro L W hW h0 f hf
  apply separate_share hc hr hW he _ hf
  let M (i : Fin d) := multThree hc (vertical_cont (share_cont hr i m))
  let D : ThreeDual T := ∑ i, (W i).comp (M i)
  have hd (a : Three T) : D a = ∑ i, W i (M i a) := by
    simp [D]
  have hD (j P) : D (actThree hc (u j) P) = 0 := by
    apply (mul_eq_zero.mp (show kappa^h * D (actThree hc (u j) P) = 0 from ?_)).resolve_left
      (pow_ne_zero _ kappa_ne)
    rw [hd,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h0 j P)
    rw [(hL i j).apply hc (hW i) (by omega) P,act_multThree]
  intro g hg
  have hz := hu D hD g hg.continuous
  rw [hd] at hz
  simpa only [M,multThree_cube hc _ (inThree_cont hc hg.continuous)] using hz

theorem share_single [CompactSpace Q] (hc : IsCompact T) (ha : α ∈ Icc (0:ℝ) 1)
    (hq : q ≤ s) (d : ℕ) :
    ∃ c : Fin d → Fin 1 → ℝ → ℝ, (∀ i j, HClass s α (c i j)) ∧
      Separates Q T q (s+1) c := by
  obtain ⟨u,hu⟩ := weight_exists hc
  obtain ⟨r,hr⟩ := rate_exists (α := 0) ⟨le_rfl,zero_lt_one⟩
  let B : ℝ≥0 := ⟨(1-r)⁻¹,inv_nonneg.mpr (sub_nonneg.mpr hr.lt.le)⟩
  choose b hb hL using fun i : Fin d =>
    lift_weight (B := B) hu (share_cont hr i 0) (share_bound hr i 0) s
  refine ⟨fun i _ => ip s (b i),fun i _ => ip_lip_class ha (hb i) s,
    separates_lifts hc hr (m := 0) (by omega) (fun _ => u) ?_ (fun i _ => hL i)⟩
  intro W hW f hf
  refine closed_ann W ?_ (hu.dense f hf)
  rintro _ ⟨P,rfl⟩
  exact hW 0 P

theorem share_multiple [CompactSpace Q] (hc : IsCompact T) (ha : α ∈ Icc (0:ℝ) 1)
    (h1 : l+1+q ≤ h) (h2 : α = 1 → l+2+q ≤ h) (d : ℕ) :
    ∃ c : Fin d → Fin (l+2) → ℝ → ℝ, (∀ i j, HClass (l+h) α (c i j)) ∧
      Separates Q T q h c := by
  obtain ⟨a,ha',hd⟩ := baseRow_dense hc l
  let γ := if α = 1 then 0 else α
  have hγ : γ ∈ Ico (0:ℝ) 1 := by
    unfold γ
    split_ifs with hα
    · exact ⟨le_rfl,zero_lt_one⟩
    · exact ⟨ha.1,lt_of_le_of_ne ha.2 hα⟩
  obtain ⟨r,hr⟩ := rate_exists hγ
  let m := h-q-1
  have he : l = m → α = γ := by
    intro hl
    unfold γ
    split_ifs with hα
    · specialize h2 hα
      omega
    · rfl
  let c (i : Fin d) (j : Fin (l+2)) := fun y => baseRow l a j y * share d m r i y
  have hreg (i j) : HClass l α (c i j) :=
    (baseRow_reg ha ha' _ _).mul (share_reg ha hr (by omega) he i)
  refine ⟨fun i j => ip h (c i j),fun i j => (hreg i j).prim_iter h,
    separates_lifts hc hr (m := m) (by omega) (fun j => cube T (vertical (baseRow l a j)))
      (fun W hW _ hf => hd.annihilate hc (baseRow_cont _ ha'.continuous) W hW hf) ?_⟩
  intro i j
  rw [multThree_cube hc _ (inThree_cont hc (vertical_cont (baseRow_cont _ ha'.continuous j))),
    show vertical (baseRow l a j) * vertical (share d m r i) = vertical (c i j) by
      ext z : 1; simp [vertical,c]]
  exact lift_continuous hc (hreg i j).smooth.continuous _

end Ensemble

