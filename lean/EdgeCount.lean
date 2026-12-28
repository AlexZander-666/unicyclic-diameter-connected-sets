import Unique
namespace Diameter102.Graph
open SimpleGraph
variable {V : Type} [Finite V] {G : SimpleGraph V}

theorem edges_of_one (h : G.Connected) (hc : OneCycle G) :
    Nat.card G.edgeSet = Nat.card V := by
  obtain ⟨u,c,hu,hc⟩ := hc
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil c.edges (fun h => hu.not_nil (Walk.edges_eq_nil.mp h))
  obtain ⟨x,y⟩ := e
  change s(x,y) ∈ c.edges at he
  have hp : 0 < G.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,c.edges_subset_edgeSet he⟩
  have hb : ¬G.IsBridge s(x,y) := fun b => b.notMem_edges_of_isCycle hu he
  have ht : (G.deleteEdges {s(x,y)}).IsTree := by
    refine ⟨h.connected_delete_edge_of_not_isBridge hb,?_⟩
    intro v p hcy
    have hh : ∀ e ∈ p.edges, e ∈ G.edgeSet :=
      fun _ h => edgeSet_mono (deleteEdges_le _) (p.edges_subset_edgeSet h)
    have he' := (hc v (p.transfer G hh) (hcy.transfer hh) _).mpr he
    rw [Walk.edges_transfer] at he'
    have := p.edges_subset_edgeSet he'
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  have heq := (isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_coe_set_eq,edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_of_mem (c.edges_subset_edgeSet he)] at heq
  rw [Nat.card_coe_set_eq]
  omega
end Diameter102.Graph
