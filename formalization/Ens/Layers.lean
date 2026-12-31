module

public import Ens.GenerateLayer

/-! Joining generators for nested restriction kernels and counting the dyadic layers. -/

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

variable {F Z Y : Set ℂ} {U : ℂ → Col L m} {B₀ B₁ B₂ : Tuple X n m}

variable {Ω Δ : Set (X × ℂ)} {P : Pol m}

variable {C : Tuple X n k}

theorem form_append (D : C(X,Square n)) (B : Tuple X n m) (C : Tuple X n k)
    (P : Pol m) (Q : Pol k) :
    form D (Fin.append B C) (Fin.append P Q) = form D B P + form D C Q := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.add_apply,form_apply,onPolys,atX]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

omit [CompactSpace X] in
theorem fixed_append (hb : Fixed ρ _ B) (hc : Fixed ρ _ C) : Fixed ρ _ (Fin.append B C) := by
  intro hr
  funext i
  rw [Pi.star_apply]
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact congrFun (hb hr) j
  | right j => rw [Fin.append_right]; exact congrFun (hc hr) j

theorem Spans.combine (h : Spans D Ω Δ B) (g : Spans D Δ Λ C) :
    Spans D Ω Λ (Fin.append B C) := by
  intro f hf ε he
  obtain ⟨Q,b,hb,hmod⟩ := g _ hf _ (half_pos he)
  have hh : f - form D C Q + b ∈ blind D Δ := by
    rw [show f - form D C Q + b = -(form D C Q - f - b) by abel]
    exact Submodule.neg_mem _ (SModEq.sub_mem.mp hmod)
  obtain ⟨P,hP⟩ := h _ hh _ (half_pos he)
  refine ⟨Fin.append P Q,?_⟩
  rw [form_append,show form D B P + form D C Q - f =
    (form D B P - (f - form D C Q + b)) + b by abel]
  exact (hP.add (near_of_lt hb)).mono (add_halves ε).le

theorem Spans.control (h : Spans D (graph D) ∅ B) : Controllable D (ofColumns B) := by
  apply (controllable_iff_generate _ _).mpr
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨P,b,hb,hm⟩ := h f (fun _ _ h => h.elim) ε he
  rw [blind_graph,SModEq.sub_mem,Submodule.mem_bot,sub_eq_zero] at hm
  exact ⟨form D B P,⟨P,rfl⟩,by rwa [dist_comm,dist_eq_norm,hm]⟩

theorem dyadic_layers (hn : 0 < n) (hd : RealDrift ρ D) (hs : Size D (graph D) m)
    (j k : ℕ) (he : levelGraph D (2^j*k) = ∅) :
    ∃ B : Tuple X n (j*(m+1)), Fixed ρ _ B ∧ Spans D (levelGraph D k) ∅ B := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at he
    rw [he]
    exact ⟨0,fun _ => star_zero _,fun _ _ _ he =>
      ⟨0,near_of_mem (fun _ _ h => h.elim) he⟩⟩
  | succ j ih =>
    rw [pow_succ,mul_assoc] at he
    obtain ⟨A,hA,ha⟩ := generate_step hn hd hs k
    obtain ⟨B,hB,hb⟩ := ih _ he
    rw [Nat.succ_mul,Nat.add_comm]
    exact ⟨Fin.append A B,fixed_append hA hB,ha.combine hb⟩

omit [CompactSpace X] in
theorem order_bound (hD : ∀ x, D x = (A x).map ι) (hx : (x,z) ∈ graph D) :
    (op (D x)).charpoly.rootMultiplicity z ≤ maxRootOrder ι A := by
  let d (x : X) (z : ℂ) := (operator ι A x).charpoly.rootMultiplicity z
  have h (x z) : d x z = (op (D x)).charpoly.rootMultiplicity z := by rw [hD]; rfl
  let b x := ⨆ z ∈ spectrum ℂ (operator ι A x), d x z
  have h₁ (x z) : (⨆ _ : z ∈ spectrum ℂ (operator ι A x), d x z) ≤ n :=
    ciSup_le' fun _ => (h x z).trans_le (order_le D x z)
  have h₂ (x) : BddAbove (range (fun z => ⨆ _ : z ∈ spectrum ℂ (operator ι A x), d x z)) :=
    ⟨n,forall_mem_range.mpr (h₁ x)⟩
  have h₃ : BddAbove (range b) := ⟨n,forall_mem_range.mpr fun x => ciSup_le (h₁ x)⟩
  have hz : z ∈ spectrum ℂ (operator ι A x) := End.hasEigenvalue_iff_mem_spectrum.mp
    ((graph_eq hD).mp hx)
  rw [← h]
  exact (le_ciSup (f := fun _ : z ∈ spectrum ℂ (operator ι A x) => d x z)
    (Set.finite_range _).bddAbove hz).trans
    ((le_ciSup (h₂ x) z).trans (le_ciSup h₃ x))

theorem log_control (hD : ∀ x, D x = (A x).map ι) (hn : 0 < n) (hd : RealDrift ρ D)
    (hs : maxMultiplicity ι A ≤ m) :
    ∃ B : Tuple X n ((1+Nat.log 2 (maxRootOrder ι A))*(m+1)),
      Fixed ρ _ B ∧ Controllable D (ofColumns B) := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (maxRootOrder ι A)
  have he : levelGraph D (2^(1+Nat.log 2 (maxRootOrder ι A))*1) = ∅ := by
    rw [mul_one,Nat.one_add]
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨x,z⟩ ⟨hx,hk⟩
    exact ht.not_ge (hk.trans (order_bound hD hx))
  obtain ⟨B,hB,hg⟩ := dyadic_layers hn hd (size_graph hD hs) _ _ he
  rw [level_one] at hg
  exact ⟨B,hB,hg.control⟩

end Primary
end Ensemble

