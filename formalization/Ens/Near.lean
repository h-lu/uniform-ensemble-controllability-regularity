module

public import Ens.Cluster

/-! Strict estimates in a moving primary quotient. -/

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

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Submodule ℂ E}
    {u v : E}

def Near (U : Submodule ℂ E) (u : E) (ε : ℝ) := ∃ v, ‖v‖ < ε ∧ u ≡ v [SMOD U]

theorem near_of_lt (h : ‖u‖ < ε) : Near U u ε := ⟨_,h,SModEq.rfl⟩

theorem near_of_mem (h : u ∈ U) (he : 0 < ε) : Near U u ε :=
  ⟨0,by simpa using he,SModEq.zero.mpr h⟩

theorem Near.of_mod (h : Near U v ε) (hu : u ≡ v [SMOD U]) : Near U u ε := by
  obtain ⟨b,hb,hv⟩ := h
  exact ⟨_,hb,hu.trans hv⟩

theorem Near.mono (h : Near U u ε) (he : ε ≤ δ) : Near U u δ := by
  obtain ⟨b,hb,hu⟩ := h
  exact ⟨_,hb.trans_le he,hu⟩

theorem Near.add (h : Near U u ε) (h' : Near U v δ) : Near U (u+v) (ε+δ) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := h'
  exact ⟨_,(norm_add_le _ _).trans_lt (add_lt_add ha hb),hu.add hv⟩

theorem Near.smul {c : ℂ} (h : Near U u ε) (hc : ‖c‖ ≤ 1) : Near U (c • u) ε := by
  obtain ⟨b,hb,hu⟩ := h
  exact ⟨_,by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hb,
    hu.smul c⟩

theorem convex_near (U : Submodule ℂ E) (ε) : Convex ℝ {u | Near U u ε} := by
  rintro u ⟨b,hb,hu⟩ v ⟨c,hc,hv⟩ x y hx hy he
  refine ⟨x • b + y • c,mem_ball_zero_iff.mp
    (convex_ball (0:E) ε (mem_ball_zero_iff.mpr hb) (mem_ball_zero_iff.mpr hc) hx hy he),?_⟩
  rw [SModEq.sub_mem,add_sub_add_comm,← smul_sub,← smul_sub]
  exact U.add_mem (U.smul_of_tower_mem x (SModEq.sub_mem.mp hu))
    (U.smul_of_tower_mem y (SModEq.sub_mem.mp hv))

theorem convex_mod (U : Submodule ℂ E) (v : E) : Convex ℝ {u | u ≡ v [SMOD U]} := by
  intro u hu w hw x y hx hy he
  change x • u + y • w ≡ v [SMOD U]
  have e : x • u + y • w - v = x • (u-v) + y • (w-v) := by
    rw [smul_sub,smul_sub,← add_sub_add_comm,← add_smul,he,one_smul]
  rw [SModEq.sub_mem,e]
  exact U.add_mem (U.smul_of_tower_mem x (SModEq.sub_mem.mp hu))
    (U.smul_of_tower_mem y (SModEq.sub_mem.mp hw))

end

theorem near_iff : Near (lost T z L) a ε ↔ ∃ b, ‖a - (shift T z ^ L) b‖ < ε := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨b,hb⟩ := SModEq.sub_mem.mp he
    exact ⟨b,by rwa [hb,sub_sub_cancel]⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,hb,SModEq.sub_mem.mpr ⟨b,by rw [sub_sub_cancel]⟩⟩

theorem near_open {Y : Type*} [TopologicalSpace Y] {F : Y → Square n} {u : Y → V n}
    {f : Y → ℂ} (hF : Continuous F) (hf : Continuous f) (hu : Continuous u) (L : ℕ) (ε : ℝ) :
    IsOpen {y | Near (lost (op (F y)) (f y) L) (u y) ε} := by
  simp only [near_iff,ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_lt
    ((hu.sub (power_cont hF hf continuous_const L)).norm) continuous_const

theorem over_open {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W] {s : Set Y}
    (hs : IsCompact s) {π : Y → W} (hπ : Continuous π) [T2Space W] {P : Y → Prop}
    (hP : IsOpen {y | P y}) :
    IsOpen {w | ∀ y ∈ s, π y = w → P y} := by
  convert ((hs.inter_right hP.isClosed_compl).image hπ).isClosed.isOpen_compl using 1
  ext w
  simp [mem_image]
  grind

theorem above_open {P : X × ℂ → Prop} (hk : IsCompact Γ) (hP : IsOpen {p | P p}) :
    IsOpen {x | ∀ z, (x,z) ∈ Γ → P (x,z)} := by
  convert over_open hk continuous_fst hP using 1
  ext x
  simp
  grind

end Primary
end Ensemble
