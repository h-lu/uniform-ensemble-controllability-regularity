module

public import Ens.Sharing

/-! Adjoin the d h separate monomials, reindexing and padding to any larger width. -/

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

variable {l : ℕ} {R : ℝ}

def JetSpan (Q : Set ℂ) (q : ℕ) (b : Fin d → Fin m → ℝ → ℝ) : Prop :=
  ∀ L : Fin d → RecDual Q q, (∀ j P, ∑ i, L i (record Q q (vertical (b i j) * ev P)) = 0) →
    ∀ i f, ContDiff ℝ ∞ f → L i (record Q q f) = 0

theorem jetSpan_adjoin [CompactSpace Q] (hR : 0 < R) (hQ : Q ⊆ ball 0 R)
    (ha : α ∈ Icc (0:ℝ) 1) (hq : q < h) (hm : d*h+l ≤ m)
    {c : Fin d → Fin l → ℝ → ℝ} (hreg : ∀ i j, HClass s α (c i j))
    (hc : Separates Q (closedBall 0 (R+2)) q h c) :
    ∃ b : Fin d → Fin m → ℝ → ℝ, (∀ i j, HClass s α (b i j)) ∧ JetSpan Q q b := by
  let I := (Fin d × Fin h) ⊕ Fin l
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m) by simpa [I] using hm)
  let B : Fin d → I → ℝ → ℝ := fun i => Sum.elim
    (fun a => if i = a.1 then fun y => y^a.2.val else fun _ => 0) (c i)
  let b : Fin d → Fin m → ℝ → ℝ := fun i => Function.extend e (B i) (fun _ _ => 0)
  have hb (i j) : b i (e j) = B i j := e.injective.extend_apply _ _ _
  refine ⟨b,?_,?_⟩
  · intro i j
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := hj
      rw [hb]
      cases k with
      | inl a =>
        simp only [B,Sum.elim_inl]
        split_ifs
        · exact .of_succ ha (by fun_prop)
        · exact .of_succ ha contDiff_const
      | inr j => exact hreg i j
    · unfold b
      rw [Function.extend_apply' _ _ _ hj]
      exact .of_succ ha contDiff_const
  intro L h0
  have hM (i : Fin d) : Moments h (L i) := by
    intro k hk P
    have hz := h0 (e (.inl (i,⟨k,hk⟩))) P
    rw [Finset.sum_eq_single i] at hz
    · simpa [hb,B,vp] using hz
    · intro j _ hne
      have hv : vertical (fun _ => 0) = 0 := by ext1; simp [vertical]
      simp [hb,B,hne,hv]
    · simp
  choose W hW using fun i => (hM i).factor hq hR hQ (isCompact_closedBall 0 (R+2)) (Subset.refl _)
  have he (j P) : ∑ i, L i (record Q q (vertical (c i j) * ev P)) = 0 := by
    simpa only [hb,B,Sum.elim_inr] using h0 (e (.inr j)) P
  intro i f hf
  rw [← hW i f hf]
  exact hc L W hW he _ (dbJ_inf hf _) i

theorem jetSpan_exists (hc : IsCompact Q) (ha : α ∈ Icc (0:ℝ) 1) (hq : q ≤ s)
    (hm : columnCount d s q α ≤ m) :
    ∃ b : Fin d → Fin m → ℝ → ℝ, (∀ i j, HClass s α (b i j)) ∧ JetSpan Q q b := by
  let _ := isCompact_iff_compactSpace.mp hc
  obtain ⟨R,hR,hQ⟩ := comp_enlarge hc
  have ht := isCompact_closedBall (0:ℂ) (R+2)
  let t := (s + q + if α = 1 then 1 else 0) / 2
  change d * (t+1) + (s-t+1) ≤ m at hm
  have hlo : q ≤ t := by unfold t; split_ifs <;> omega
  have hhi : t ≤ s := by unfold t; split_ifs <;> omega
  by_cases he : t = s
  · obtain ⟨c,hr,hs⟩ := share_single (Q := Q) ht ha hq d
    exact jetSpan_adjoin hR hQ ha (by omega) (by simpa [he] using hm) hr hs
  let l := s-(t+1)
  have h1 : l+1+q ≤ t+1 := by unfold l t; split_ifs <;> omega
  have h2 : α = 1 → l+2+q ≤ t+1 := by intro h; unfold l t; rw [ite_eq_left h]; omega
  obtain ⟨c,hr,hs⟩ := share_multiple (Q := Q) ht ha h1 h2 d
  rw [show l+(t+1) = s by omega] at hr
  exact jetSpan_adjoin hR hQ ha (by omega) (by omega) hr hs

end Ensemble

