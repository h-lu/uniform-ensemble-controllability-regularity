module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section

namespace Ensemble

theorem tietze_complex {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [NormalSpace Z] {e : Y → Z} (he : Topology.IsClosedEmbedding e) (f : C(Y,ℂ)) :
    ∃ g : C(Z,ℂ), ∀ y, g (e y) = f y := by
  have : TietzeExtension.{_} ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨g,hg⟩ := f.exists_extension he
  exact ⟨g,fun y => DFunLike.congr_fun hg y⟩

end Ensemble
