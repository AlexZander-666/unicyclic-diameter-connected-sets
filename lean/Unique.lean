import Target
namespace Diameter102.Graph
open SimpleGraph

variable {V : Type} [Finite V] {G : SimpleGraph V}

theorem cycle_support (h : G.Connected) (hn : Nat.card G.edgeSet = Nat.card V)
    {u v : V} {c : G.Walk u u} {p : G.Walk v v} (hc : c.IsCycle) (hp : p.IsCycle)
    {e : Sym2 V} (he : e ∈ c.edges) : e ∈ p.edges := by
  obtain ⟨x,y⟩ := e
  have hb : ¬G.IsBridge s(x,y) := fun b => b.notMem_edges_of_isCycle hc he
  have ht : (G.deleteEdges {s(x,y)}).IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨h.connected_delete_edge_of_not_isBridge hb, ?_⟩
    rw [Nat.card_coe_set_eq, edgeSet_deleteEdges,
      Set.ncard_sdiff_singleton_of_mem (c.edges_subset_edgeSet he), ← Nat.card_coe_set_eq, hn]
    let : Nonempty V := ⟨x⟩
    have : 0 < Nat.card V := Nat.card_pos
    omega
  by_contra H
  apply ht.isAcyclic _ (hp.transfer (H := G.deleteEdges {s(x,y)}) ?_)
  intro e he'
  rw [edgeSet_deleteEdges]
  exact ⟨p.edges_subset_edgeSet he', fun eq => H (by change s(x,y) ∈ p.edges; rw [← (show e = s(x,y) from eq)]; exact he')⟩

theorem one_of_edges (h : G.Connected) (hn : Nat.card G.edgeSet = Nat.card V) :
    OneCycle G := by
  have hnac : ¬G.IsAcyclic := by
    intro ha
    have := (isTree_iff_connected_and_card.mp (show G.IsTree from ⟨h,ha⟩)).2
    omega
  unfold IsAcyclic at hnac
  push Not at hnac
  obtain ⟨x,c,hc⟩ := hnac
  exact ⟨x,c,hc,fun _ _ hp _ => ⟨cycle_support h hn hp hc, cycle_support h hn hc hp⟩⟩

variable {n d a j l : ℕ}

def dest (d a j l x : ℕ) : ℕ :=
  if x < a+j then x+1 else if x = a+j then d+l-1 else
    if x ≤ d then x-1 else if x = d+1 then a else if x < d+l then x-1 else a

theorem model_edges (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) (hg : 3 ≤ j+l) :
    Nat.card (model n d a j l).edgeSet = Nat.card (Fin n) := by
  let f : Fin n → Fin n := fun x => ⟨dest d a j l x.val, by unfold dest; split_ifs <;> omega⟩
  have hf (x : Fin n) : (f x).val = dest d a j l x.val := rfl
  have noflip (x y : Fin n) (hx : x = f y) (hy : f x = y) : False := by
    have e := (congrArg Fin.val hx).trans (hf y)
    have e' := (congrArg Fin.val hy.symm).trans (hf x)
    unfold dest at e e'
    split_ifs at e e' <;> omega
  have inj : Function.Injective (fun x : Fin n => s(x,f x)) := by
    intro x y eq
    exact (Sym2.eq_iff.mp eq).elim And.left (fun h => (noflip x y h.1 h.2).elim)
  have image : (model n d a j l).edgeSet = Set.range (fun x => s(x,f x)) := by
    ext e
    obtain ⟨x,y⟩ := e
    rw [mem_edgeSet, Set.mem_range]
    constructor
    · intro h
      have H : f x = y ∨ f y = x := by
        simp only [Fin.ext_iff,hf,dest]
        simp only [model,fromRel_adj,ne_eq,Fin.ext_iff] at h
        split_ifs <;> omega
      rcases H with h|h
      · exact ⟨x,by rw [h]⟩
      · exact ⟨y,by rw [h,Sym2.eq_swap]⟩
    · rintro ⟨t,ht⟩
      have adj : (model n d a j l).Adj t (f t) := by
        simp only [model,fromRel_adj,ne_eq,Fin.ext_iff,hf,dest]
        split_ifs <;> omega
      rcases Sym2.eq_iff.mp ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact adj
      · exact adj.symm
  rw [Nat.card_coe_set_eq,image,Set.ncard_range_of_injective inj]

theorem model_one (hn : d+l ≤ n) (hl : 2 ≤ l) (ha : a+j ≤ d) (hg : 3 ≤ j+l)
    (h : (model n d a j l).Connected) : OneCycle (model n d a j l) :=
  one_of_edges h (model_edges hn hl ha hg)

end Diameter102.Graph
