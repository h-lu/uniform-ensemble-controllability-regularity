module

public import Ens.Prescription
public import Ens.PoleChoice
public import Ens.Reflect

/-! Open approximation requests and conversion from a relative jet approximation to a polynomial orbit. -/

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

theorem all_open {E T : Type*} [TopologicalSpace E] [TopologicalSpace T] [CompactSpace T]
    {P : E → T → Prop} (h : IsOpen {p : E × T | P p.1 p.2}) :
    IsOpen {e | ∀ t, P e t} := by
  convert (isClosedMap_fst_of_compactSpace _ h.isClosed_compl).isOpen_compl using 1
  ext e
  simp [mem_image]

def Works (D : C(X,Square n)) (Γ : Set (X × ℂ)) (L : ℕ) (B : Tuple X n m)
    (f : C(X,V n)) (ε : ℝ) :=
  ∃ P : Pol m, ∀ x z, (x,z) ∈ Γ →
    Near (lost (op (D x)) z L) (form D B P x - f x) ε

def Generates (D : C(X,Square n)) (Γ : Set (X × ℂ)) (L : ℕ) (B : Tuple X n m) :=
  ∀ f ε, 0 < ε → Works D Γ L B f ε

theorem works_open (D : C(X,Square n)) (hk : IsCompact Γ) (L m) (f : C(X,V n)) (ε : ℝ) :
    IsOpen {B : Tuple X n m | Works D Γ L B f ε} := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp hk
  apply open_exists_fixed
  intro P
  let x (p : Tuple X n m × Γ) := p.2.val.1
  have hx : Continuous x := (continuous_subtype_val.comp continuous_snd).fst
  have hz := (continuous_subtype_val (p := (· ∈ Γ)) |>.comp
    (continuous_snd (X := Tuple X n m))).snd
  convert all_open (P := fun B : Tuple X n m => fun p : Γ =>
    Near (lost (op (D p.val.1)) p.val.2 L) (form D B P p.val.1 - f p.val.1) ε)
    (near_open (D.continuous.comp hx) hz (((form_cont D P).comp continuous_fst).eval hx
      |>.sub (f.continuous.comp hx)) L ε) using 1
  ext B
  simp

theorem works_triangle (h : Works D Γ L B g δ) (hle : dist f g + δ < ε) :
    Works D Γ L B f ε := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P,fun x z hz => ?_⟩
  have he : ‖g x - f x‖ < ε-δ := by
    apply lt_of_le_of_lt ((g-f).norm_coe_le_norm x)
    rw [← dist_eq_norm,dist_comm]; linarith
  rw [← sub_add_sub_cancel (form D B P x) (g x) (f x)]
  exact ((hp x z hz).add (near_of_lt he)).mono (by linarith)

def disc (D : C(X,Square n)) := closedBall (0 : ℂ) ‖act D‖

theorem disc_compact (D : C(X,Square n)) : IsCompact (disc D) := isCompact_closedBall _ _

instance : CompactSpace (disc D) := isCompact_iff_compactSpace.mp (disc_compact _)

theorem disc_sym (D : C(X,Square n)) (ρ) : SymSet ρ (disc D) :=
  fun _ z hz => by simpa [disc] using hz

theorem in_disc (h : (x,z) ∈ graph D) : z ∈ disc D := mem_closedBall_zero_iff.mpr (graph_bound h)

def Pass (D : C(X,Square n)) (Γ : Set (X × ℂ)) (B : Tuple X n m) (G : C(disc D,Col L m))
    (f : C(X,V n)) (ε : ℝ) :=
  ∀ x (z : disc D), (x,z.val) ∈ Γ →
    Near (lost (op (D x)) z.val L) (appJ D z.val B (G z) x - f x) ε

theorem pass_open (D : C(X,Square n)) (hk : IsCompact Γ) (m L) (f : C(X,V n)) (ε : ℝ) :
    IsOpen {q : Tuple X n m × C(disc D,Col L m) | Pass D Γ q.1 q.2 f ε} := by
  let E := Tuple X n m × C(disc D,Col L m)
  let R (q : E × (X × disc D)) :=
    Near (lost (op (D q.2.1)) q.2.2.val L)
      (appJ D q.2.2.val q.1.1 (q.1.2 q.2.2) q.2.1 - f q.2.1) ε
  let T := {q : E × (X × disc D) | (q.2.1,q.2.2.val) ∈ Γ}
  have ht : IsClosed T := hk.isClosed.preimage
    (continuous_snd.fst.prodMk (continuous_subtype_val.comp continuous_snd.snd))
  have hx : Continuous (fun q : E × (X × disc D) => q.2.1) := continuous_snd.fst
  have hz : Continuous (fun q : E × (X × disc D) => q.2.2.val) :=
    continuous_subtype_val.comp continuous_snd.snd
  have hr : IsOpen {q | R q} := near_open (D.continuous.comp hx) hz
    (((appJ_cont D hz continuous_fst.fst
      (continuous_fst.snd.eval continuous_snd.snd)).eval hx).sub (f.continuous.comp hx)) _ _
  convert all_open (P := fun e : E => fun p : X × disc D => (e,p) ∈ Tᶜ ∪ {q | R q})
    (ht.isOpen_compl.union hr) using 1
  ext e
  simp [Pass,T,R,imp_iff_not_or]

  rfl

def jetMap (D : C(X,Square n)) (L) (P : Pol m) : C(disc D,Col L m) :=
  ⟨fun z => jets L P z, (jets_cont _ _).comp continuous_subtype_val⟩

def onDisc (D : C(X,Square n)) {E : Type*} [TopologicalSpace E] (G : C(ℂ,E)) : C(disc D,E) :=
  ⟨_,G.continuous.comp continuous_subtype_val⟩

theorem pass_of_rank (h : Setting D Γ ρ L m) (hr : ∀ z, RankAt D Γ z B)
    (f : C(X,V n)) (he : 0 < ε) : ∃ G : C(ℂ,Col L m), Pass D Γ B (onDisc D G) f ε := by
  let := NeZero.of_pos h.positive
  obtain ⟨G,hG⟩ := jet_approx (L := L) h.size h.compact hr f he
  exact ⟨G,fun x z hz => (near_slice h.compact he).mp (hG z) x hz⟩

theorem pass_works (hk : IsCompact Γ) (hs : Γ ⊆ graph D) {R : Set ℂ}
    {y : Dir ρ (disc D) L m} {H : C(disc D,Col L m)} {P : Pol m}
    (h : Pass D Γ B (H + jetMap D L P) f ε) (ha : CanApprox R y H)
    (hv : ∀ z : disc D, z.val ∉ R → appJ D z.val B (y.val z) ∈ slice D Γ z.val L) :
    Works D Γ L B f ε := by
  have ho := (pass_open D hk m L f ε).preimage
    (show Continuous (fun G : C(disc D,Col L m) => (B,G + jetMap D L P)) from
      continuous_const.prodMk (continuous_id.add continuous_const))
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho H h
  obtain ⟨Q,c,hc,hQ⟩ := ha r hr
  have h' : Pass D Γ B (mixMap y Q c + jetMap D L P) f ε :=
    hr' (mem_ball.mpr ((ContinuousMap.dist_lt_iff hr).mpr hQ))
  refine ⟨Q+P,fun x z hz => ?_⟩
  let w : disc D := ⟨z,in_disc (hs hz)⟩
  refine (h' x w hz).of_mod (SModEq.sub ?_ SModEq.rfl)
  have h0 : appJ D z B (times (y.val w) (c z)) ∈ slice D Γ z L := by
    by_cases hR : z ∈ R
    · rw [show c z = 0 from hc hR,times_zero,map_zero]
      exact Submodule.zero_mem _
    exact fun x hx => combine_annihilate (hv w hR x hx) _
  have e : (mixMap y Q c + jetMap D L P) w = jets L (Q+P) z + times (y.val w) (c z) := by
    rw [jets_add]
    exact add_right_comm _ _ _
  rw [e,map_add,ContinuousMap.add_apply]
  have he := appJ_poly D z Γ L B (Q+P)
  have ht := he.add (SModEq.zero.mpr h0)
  rw [add_zero] at ht
  exact SModEq.sub_mem.mpr ((SModEq.sub_mem.mp ht.symm) x hz)

end Primary
end Ensemble
