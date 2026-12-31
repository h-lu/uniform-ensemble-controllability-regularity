module

public import Ens.Subdivide

/-! Local error estimates for polynomial sequences, including normalized derivatives. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology Polynomial
open scoped ContDiff ComplexConjugate
variable {j k l m n L : ℕ} {P R : Polynomial ℂ} {z w : ℂ} {x t a b r ε : ℝ}

namespace Trunc

variable {φ : ℝ → ℝ} {J : Set ℝ} {ι : Type*} {F : Filter ι}
  {N : ι → ℕ} {u : ι → ℝ}

open Curves
variable {τ : ℂ → ℝ} {U S T : Set ℝ} {Z : Set ℂ} {v : ℂ → Col L m}

variable {E : Type*} [NormedAddCommGroup E] {f g : ℕ → ℂ → E}
  {p q : ℕ → Polynomial ℂ} {D : Set ℂ}

abbrev around (z : ℂ) := (atTop : Filter ℕ) ×ˢ 𝓝 z

def Small (D : Set ℂ) (f : ℕ → ℂ → E) :=
  ∀ z ∈ D, Tendsto (fun i : ℕ × ℂ => f i.1 i.2) (around z) (𝓝 0)

theorem Small.mono (hf : Small D f) (hZ : Z ⊆ D) : Small Z f :=
  fun z hz => hf z (hZ hz)

theorem Small.uniform (hf : Small D f) (hk : IsCompact Z) (hZ : Z ⊆ D) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Z, ‖f n z‖ < ε :=
  compact_zero hk he fun z hz => (hf z (hZ hz)).mono_left
    (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

theorem Small.add (hf : Small D f) (hg : Small D g) :
    Small D (fun n z => f n z + g n z) := by
  intro z hz
  simpa only [add_zero] using! (hf z hz).add (hg z hz)

theorem Small.sub (hf : Small D f) (hg : Small D g) :
    Small D (fun n z => f n z - g n z) := by
  intro z hz
  simpa only [sub_zero] using! (hf z hz).sub (hg z hz)

theorem small_of_uniform {K : Set ℂ} (hu : Z ⊆ interior K)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ < ε) : Small Z f := by
  intro z hz
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 z)).eventually (hf ε he),
    tendsto_snd.eventually (show ∀ᶠ y in 𝓝 z, y ∈ K from mem_interior_iff_mem_nhds.mp (hu hz))]
    with i h hi
  rw [dist_zero_right]
  exact h _ hi

theorem small_locally (ho : IsOpen D) :
    Small D f ↔ TendstoLocallyUniformlyOn f 0 atTop D := by
  simp only [Small,Metric.tendstoLocallyUniformlyOn_iff,Pi.zero_apply,dist_zero_left,
    Metric.tendsto_nhds,dist_zero_right,around]
  constructor
  · intro h ε he z hz
    rw [ho.nhdsWithin_eq hz]
    obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp (h z hz ε he)
    exact ⟨{x | b x},hb,ha.mono fun n hn _ hx => hab hn hx⟩
  · intro h z hz ε he
    obtain ⟨t,ht,ht'⟩ := h ε he z hz
    rw [ho.nhdsWithin_eq hz] at ht
    exact eventually_prod_iff.mpr ⟨_,ht',fun x => x ∈ t,ht,fun hn _ hx => hn _ hx⟩

theorem small_deriv (ho : IsOpen D) (h : Small D (fun n => ev (p n))) :
    Small D (fun n => ev (derivative (p n))) := by
  have ht := ((small_locally ho).mp h).deriv
    (Eventually.of_forall fun n => (ev_entire (p n)).differentiableOn) ho
  have he (P : Polynomial ℂ) : deriv (ev P) = ev (derivative P) :=
    funext fun _ => P.deriv
  simp only [Function.comp_def,he,deriv_zero] at ht
  exact (small_locally ho).mpr ht

theorem small_pd (ho : IsOpen D) (h : Small D (fun n => ev (p n))) (j : ℕ) :
    Small D (fun n => ev (pd j (p n))) := by
  induction j with
  | zero => exact h
  | succ j ih => simp only [pd_succ]; exact small_deriv ho ih

theorem small_jet (ho : IsOpen D) (h : Small D (fun n => ev (p n))) (L : ℕ) :
    Small D (fun n => jet L (p n)) := by
  intro z hz
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [jet_pd,Pi.zero_apply]
  simpa only [zero_div] using! (small_pd ho h i.val z hz).div_const (i.val.factorial : ℂ)

end Trunc
end Ensemble

