module

public import Ens.LineSelect

/-! Paths with a variable scalar at the second endpoint and their continuous families. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology unitInterval
open scoped ComplexConjugate
namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Prop}
  {A : Set E} {a b : E} {c d : ℂ} {g h : C(I,E)}

def Allowed (κ : Prop) (c : ℂ) := c ≠ 0 ∧ (¬ κ → c = 1)

theorem allowed_one (κ) : Allowed κ 1 := ⟨one_ne_zero,fun _ => rfl⟩

def Stable (κ : Prop) (A : Set E) := ∀ a ∈ A, ∀ c, Allowed κ c → c • a ∈ A

structure Trace (κ : Prop) (A : Set E) (a b : E) (c : ℂ) (g : C(I,E)) : Prop where
  scale : Allowed κ c
  src : g 0 = a
  dst : g 1 = c • b
  mem : ∀ t, g t ∈ A

def Connects (κ : Prop) (A : Set E) (a b : E) := ∃ c g, Trace κ A a b c g

abbrev Box := I × I

structure Fills (κ : Prop) (A : Set E) (a b : E) (c d : ℂ) (g h : C(I,E))
    (k : C(I,ℂ)) (F : C(Box,E)) : Prop where
  scale : ∀ s, Allowed κ (k s)
  start : k 0 = c
  finish : k 1 = d
  bottom : ∀ s, F (s,0) = a
  top : ∀ s, F (s,1) = k s • b
  left : ∀ t, F (0,t) = g t
  right : ∀ t, F (1,t) = h t
  mem : ∀ p, F p ∈ A

def Fillable (κ : Prop) (A : Set E) :=
  ∀ ⦃a b c d g h⦄, Trace κ A a b c g → Trace κ A a b d h →
    ∃ k F, Fills κ A a b c d g h k F

abbrev Offset (E : Type*) [NormedAddCommGroup E] := {r : C(I,E) // r 0 = 0 ∧ r 1 = 0}

abbrev Code (κ : Prop) (E : Type*) [NormedAddCommGroup E] :=
  {c : ℂ // Allowed κ c} × Offset E

def base (a b : E) (t : I) := (1-(t:ℝ)) • a + (t:ℝ) • b

@[simp] theorem base_zero (a b : E) : base a b 0 = a := by simp [base]
@[simp] theorem base_one (a b : E) : base a b 1 = b := by simp [base]

def path (a b : E) (p : Code κ E) : C(I,E) :=
  ⟨fun t => base a (p.1.val • b) t + p.2.val t,by unfold base; fun_prop⟩

@[simp] theorem path_zero (a b : E) (p : Code κ E) : path a b p 0 = a := by
  simp [path,p.2.property.1]

@[simp] theorem path_one (a b : E) (p : Code κ E) : path a b p 1 = p.1.val • b := by
  simp [path,p.2.property.2]

def pack (a b : E) (c : ℂ) (g : C(I,E)) (hc : Allowed κ c) (h0 : g 0 = a) (h1 : g 1 = c • b) :
    Code κ E :=
  (⟨c,hc⟩,⟨⟨fun t => g t - base a (c • b) t,by unfold base; fun_prop⟩,
    by simp [h0,h1]⟩)

@[simp] theorem path_pack (a b : E) (c : ℂ) (g : C(I,E)) (hc : Allowed κ c)
    (h0 h1) : path a b (pack a b c g hc h0 h1) = g := by
  apply ContinuousMap.ext
  intro t
  simp [path,pack]

theorem path_cont {Y : Type*} [TopologicalSpace Y] {a b : Y → E} {p : Y → Code κ E} {t : Y → I}
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p) (ht : Continuous t) :
    Continuous fun y => path (a y) (b y) (p y) (t y) := by
  simp only [path,base,ContinuousMap.coe_mk]
  have h₁ := continuous_subtype_val.comp hp.fst
  have h₂ := (continuous_subtype_val.comp hp.snd).eval ht
  have h := continuous_subtype_val.comp ht
  exact (((continuous_const.sub h).smul ha).add (h.smul (h₁.smul hb))).add h₂

theorem Connects.code (h : Connects κ A a b) : ∃ p : Code κ E, ∀ t, path a b p t ∈ A := by
  obtain ⟨c,g,h⟩ := h
  exact ⟨pack a b c g h.scale h.src h.dst,by rw [path_pack]; exact h.mem⟩


theorem path_ext {p q : Code κ E} (e : p.1.val = q.1.val) (hp : path a b p = path a b q) :
    p = q := by
  apply Prod.ext (Subtype.ext e)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  have he := DFunLike.congr_fun hp t
  simpa only [path,ContinuousMap.coe_mk,e,add_right_inj] using he

theorem Fillable.connect (hf : Fillable κ A) {p q : Code κ E}
    (hp : ∀ t, path a b p t ∈ A) (hq : ∀ t, path a b q t ∈ A) :
    ∃ γ : C(I,Code κ E), γ 0 = p ∧ γ 1 = q ∧ ∀ s t, path a b (γ s) t ∈ A := by
  obtain ⟨k,F,h⟩ := hf (show Trace κ A a b p.1.val (path a b p) from
    ⟨p.1.property,path_zero _ _ _,path_one _ _ _,hp⟩)
    ⟨q.1.property,path_zero _ _ _,path_one _ _ _,hq⟩
  let G (s : I) := pack a b (k s) (F.curry s) (h.scale s) (h.bottom s) (h.top s)
  have hg : Continuous G := by
    refine (k.continuous.subtype_mk h.scale).prodMk (Continuous.subtype_mk ?_ _)
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : I × I => F p - base a (k p.1 • b) p.2
    unfold base
    fun_prop
  have he (s) : path a b (G s) = F.curry s := path_pack .. 
  refine ⟨⟨G,hg⟩,path_ext (a := a) (b := b) h.start ((he 0).trans ?_),
    path_ext (a := a) (b := b) h.finish ((he 1).trans ?_),fun s t => ?_⟩
  · exact ContinuousMap.ext h.left
  · exact ContinuousMap.ext h.right
  · change path a b (G s) t ∈ A
    rw [he]
    exact h.mem (s,t)

end Selection
end Ensemble
