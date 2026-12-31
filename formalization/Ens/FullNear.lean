module

public import Ens.Planar

/-! Compact neighborhoods with connected complement, as in (5.9). -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ENat ENNReal NNReal

namespace Ensemble

universe u

open Metric Filter Topology
open scoped ComplexConjugate
variable {A B G K U V : Set ℂ} {z w : ℂ} {r : ℝ}

theorem outside_disk (r : ℝ) : IsConnected (closedBall (0:ℂ) r)ᶜ := by
  constructor
  · refine ⟨((|r|+1:ℝ):ℂ),fun h => ?_⟩
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
    linarith [le_abs_self r]
  apply preconnected_compl_of_unbounded_components isBounded_closedBall
  intro z hz hb
  apply hz
  rw [mem_closedBall_zero_iff]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (differentiable_id (𝕜 := ℂ)).diffContOnCl _ (subset_closure (mem_connectedComponentIn hz))
  intro w hw
  have hh := component_frontier isClosed_closedBall.isOpen_compl z hw
  rw [compl_compl,mem_closedBall_zero_iff] at hh
  exact hh

structure Inside (A G U : Set ℂ) : Prop where
  op : IsOpen U
  conn : IsConnected U
  contains : A ⊆ U
  inner : closure U ⊆ G

theorem Inside.union (h : Inside A G U) (k : Inside B G V) (he : (U ∩ V).Nonempty) :
    Inside A G (U ∪ V) := by
  refine ⟨h.op.union k.op,h.conn.union he k.conn,h.contains.trans subset_union_left,?_⟩
  rw [closure_union]
  exact union_subset h.inner k.inner

theorem inside_extend (hg : IsOpen G) (hc : IsConnected G) (hi : Inside A G A) :
    ∀ z ∈ G, ∃ U, Inside A G U ∧ z ∈ U := by
  let S := {z : ℂ | ∃ U, Inside A G U ∧ z ∈ U}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun z ⟨U,h,hz⟩ =>
    mem_of_superset (h.op.mem_nhds hz) (fun _ hx => ⟨U,h,hx⟩)
  obtain ⟨w,hw⟩ := hi.conn.nonempty
  have hs : G ⊆ S := by
    refine hc.isPreconnected.subset_of_closure_inter_subset ho
      ⟨w,hi.inner (subset_closure hw),A,hi,hw⟩ ?_
    rintro x ⟨hx,hx'⟩
    obtain ⟨δ,hd,h⟩ := nhds_basis_closedBall.mem_iff.mp (hg.mem_nhds hx')
    obtain ⟨t,ht,U,hu,ht'⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x hd)
    have hb : Inside (ball x δ) G (ball x δ) :=
      ⟨isOpen_ball,isConnected_ball hd,Subset.rfl,(closure_ball_subset_closedBall.trans h)⟩
    exact ⟨_,hu.union hb ⟨t,ht',ht⟩,.inr (mem_ball_self hd)⟩
  exact fun _ h => hs h

theorem inside_compact (hg : IsOpen G) (hc : IsConnected G) (hi : Inside A G A)
    (hk : IsCompact K) (hs : K ⊆ G) :
    ∃ U, Inside A G U ∧ K ⊆ U := by
  refine hk.induction_on (p := fun S => ∃ U, Inside A G U ∧ S ⊆ U)
    ⟨_,hi,empty_subset _⟩ ?_ ?_ ?_
  · exact fun _ _ h ⟨U,hu,he⟩ => ⟨_,hu,h.trans he⟩
  · rintro S T ⟨U,hu,hU⟩ ⟨V,hv,hV⟩
    obtain ⟨z,hz⟩ := hi.conn.nonempty
    exact ⟨_,hu.union hv ⟨z,hu.contains hz,hv.contains hz⟩,union_subset_union hU hV⟩
  · intro x hx
    obtain ⟨U,hu,he⟩ := inside_extend hg hc hi _ (hs hx)
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (hu.op.mem_nhds he),_,hu,Subset.rfl⟩

theorem full_neighborhood (hk : IsCompact K) (hc : IsConnected Kᶜ)
    (ho : IsOpen U) (hku : K ⊆ U) :
    ∃ N : Set ℂ, IsCompact N ∧ IsConnected Nᶜ ∧ K ⊆ interior N ∧ N ⊆ U := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball 0).mp hk.isBounded
  let A := (closedBall (0:ℂ) R)ᶜ
  have hi : Inside A Kᶜ A := by
    refine ⟨isClosed_closedBall.isOpen_compl,outside_disk _,Subset.rfl,?_⟩
    rw [show A = _ from rfl,closure_compl]
    exact compl_subset_compl.mpr (hR.trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨V,hv,hV⟩ := inside_compact hk.isClosed.isOpen_compl hc hi
    ((isCompact_closedBall 0 R).diff ho) (fun _ h he => h.2 (hku he))
  have hsub : Vᶜ ⊆ closedBall 0 R := compl_subset_comm.mp hv.contains
  refine ⟨Vᶜ,(isCompact_closedBall 0 R).of_isClosed_subset hv.op.isClosed_compl hsub,
    by rw [compl_compl]; exact hv.conn,?_,fun z hz => by_contra fun h => hz (hV ⟨hsub hz,h⟩)⟩
  rw [interior_compl]
  exact subset_compl_comm.mp hv.inner

end Ensemble

