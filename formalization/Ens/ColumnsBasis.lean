module

public import Ens.GenericRank
public import Ens.KernelFrame

/-! Quotient coordinates adapted to real data at a real value. -/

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

open Ensemble.Selection

theorem Setting.forget (h : Setting D Γ ρ L m) : Setting D Γ False L m :=
  ⟨h.compact,h.sub,fun r => r.elim,fun r => r.elim,h.positive,h.inputs,h.size,h.reg,h.enough⟩

theorem select_basis {p : C(X,V n) →L[ℂ] Scalars k} (hp : Coords D Γ z p)
    (hr : RankAt D Γ z B) :
    ∃ (b : Basis (Fin k) ℂ (Scalars k)) (f : Fin k → Fin m), ∀ i, b i = p (B (f i)) := by
  let w (i) := p (B i)
  have hW : ⊤ ≤ Submodule.span ℂ (range w) := by
    intro x _
    obtain ⟨a,ha⟩ := hr.onto hp x
    rw [← ha,mix_apply,map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  obtain ⟨J,g,hg,he,hi⟩ := exists_linearIndependent' ℂ w
  let := Finite.of_injective g hg
  let := Fintype.ofFinite J
  let b := Basis.mk hi (he.symm ▸ hW)
  have h : Fintype.card J = k := (finrank_eq_card_basis b).symm.trans (by simp [Scalars])
  let e := Fintype.equivFinOfCardEq h
  exact ⟨b.reindex e,g ∘ e.symm,fun i => by rw [Basis.reindex_apply]; exact Basis.mk_apply ..⟩

structure ColumnsBasis (D : C(X,Square n)) (Γ : Set (X × ℂ)) (ρ : Prop) (z : ℂ) (k : ℕ) where
  q : C(X,V n) →L[ℂ] Scalars k
  coords : Coords D Γ z q
  P : Tuple X n k
  fixed : Fixed ρ _ P
  read : ∀ a, q (mix P a) = a
  real : ∀ f, Fixed ρ _ f → Fixed ρ _ (q f)

theorem columns_basis (h : Setting D Γ ρ L m) (hz : Fixed ρ _ z)
    (hB : Fixed ρ _ B) (hr : RankAt D Γ z B) (hk : width D Γ z = k) :
    Nonempty (ColumnsBasis D Γ ρ z k) := by
  obtain ⟨p,hp⟩ := exists_coords (h.size.rows z) hk
  obtain ⟨b,f,hf⟩ := select_basis hp hr
  let P := fun i => B (f i)
  let q := b.equivFunL.toContinuousLinearMap.comp p
  have he (g) : q g = b.equivFun (p g) := rfl
  have hc : Coords D Γ z q := by
    refine ⟨b.equivFun.surjective.comp hp.onto,fun g => ?_⟩
    rw [he,map_eq_zero_iff _ b.equivFun.injective,hp.zero]
  have hP : Fixed ρ _ P := fun h => funext fun i => congrFun (hB h) (f i)
  have hq (a) : q (mix P a) = a := by
    rw [he,← LinearEquiv.eq_symm_apply,b.equivFun_symm_apply,mix_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hf]
  refine ⟨q,hc,P,hP,hq,fun g hg r => ?_⟩
  have hh := star_slice h.drift h.sym r ((hc.zero (g - mix P (q g))).mp
    (by rw [map_sub,hq,sub_self]))
  rw [star_sub,star_mix,hP r,hg r,show conj z = z from hz r] at hh
  have ht := (hc.zero _).mpr hh
  rw [map_sub,hq,sub_eq_zero] at ht
  exact ht.symm

structure Ground (K : Type) [RCLike K] (ρ : Prop) where
  ofK : K →+* ℂ
  back : ℂ → K
  cont : Continuous ofK
  rev : Continuous back
  roundtrip : ∀ a, Fixed ρ _ a → ofK (back a) = a
  fixed : ∀ a, Fixed ρ _ (ofK a)

def groundReal : Ground ℝ True :=
  ⟨Complex.ofRealHom,Complex.re,Complex.continuous_ofReal,Complex.continuous_re,
    fun _ h => Complex.conj_eq_iff_re.mp (h trivial),fun _ _ => Complex.conj_ofReal _⟩

def groundComplex : Ground ℂ False :=
  ⟨RingHom.id _,id,continuous_id,continuous_id,fun _ _ => rfl,fun _ h => h.elim⟩

end Primary
end Ensemble

