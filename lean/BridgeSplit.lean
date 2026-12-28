import Target
import Pull

/-! # The two induced sides of a bridge -/

namespace Diameter102.Graph
open SimpleGraph Sum

variable {V : Type} {G : SimpleGraph V} {p x u v : V}

/-- The side of p after removing p-x. -/
def bridgeSide (G : SimpleGraph V) (p x : V) : Set V :=
  {y | (G.deleteEdges {s(p,x)}).Reachable p y}

theorem bridgeSide_self : p ∈ bridgeSide G p x := Reachable.rfl

theorem bridgeSide_other (hb : G.IsBridge s(p,x)) : x ∈ (bridgeSide G p x)ᶜ :=
  isBridge_iff.mp hb

theorem bridgeSide_connected (G : SimpleGraph V) (p x : V) :
    (G.induce (bridgeSide G p x)).Connected := by
  let F := G.deleteEdges {s(p,x)}
  have h : bridgeSide G p x = (F.connectedComponentMk p).supp := by
    ext y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
    rfl
  rw [h]
  exact Connected.mono (G := F.induce (F.connectedComponentMk p).supp)
    (fun {a b} e ↦ (deleteEdges_adj.mp (show F.Adj a.val b.val from e)).1)
    (F.connectedComponentMk p).connected_toSimpleGraph

theorem bridgeSide_compl (hc : G.Connected) (hb : G.IsBridge s(p,x)) :
    (bridgeSide G p x)ᶜ = bridgeSide G x p := by
  ext y
  change (¬ (G.deleteEdges {s(p,x)}).Reachable p y) ↔
    (G.deleteEdges {s(x,p)}).Reachable x y
  rw [Sym2.eq_swap (a := x) (b := p)]
  constructor
  · intro h
    by_contra h'
    obtain ⟨w, hw⟩ := hc.exists_isPath p y
    exact h (reachable_deleteEdges_iff_exists_walk.mpr ⟨w,
      hw.isTrail.not_mem_edges_of_not_reachable (isBridge_iff.mp hb)
        (fun e ↦ h' e.symm)⟩)
  · exact fun h h' ↦ isBridge_iff.mp hb (h'.trans h.symm)

theorem bridgeSide_compl_connected (hc : G.Connected) (hb : G.IsBridge s(p,x)) :
    (G.induce (bridgeSide G p x)ᶜ).Connected := by
  rw [bridgeSide_compl hc hb]
  exact bridgeSide_connected G x p

/-- Every cross-edge, in the orientation from the p-side to the x-side, is p-x. -/
theorem bridgeSide_cross (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (hu : u ∈ bridgeSide G p x) (hv : v ∈ (bridgeSide G p x)ᶜ) :
    G.Adj u v ↔ u = p ∧ v = x := by
  constructor
  · intro h
    have he : s(u,v) = s(p,x) := by
      by_contra hn
      have hz : (G.deleteEdges {s(p,x)}).Adj u v :=
        deleteEdges_adj.mpr ⟨h, hn⟩
      exact hv ((show (G.deleteEdges {s(p,x)}).Reachable p u from hu).trans hz.reachable)
    rcases Sym2.eq_iff.mp he with h' | ⟨_, rfl⟩
    · exact h'
    · exact False.elim (hv bridgeSide_self)
  · rintro ⟨rfl, rfl⟩
    exact hb.reachable_iff_adj.mp (hc _ _)

/-- Rejoining the two induced graphs by the designated bridge recovers the graph.
The map forgets only the side tags. -/
noncomputable def bridgeSplitIso (hc : G.Connected) (hb : G.IsBridge s(p,x)) :
    Pull.original (G.induce (bridgeSide G p x)) (G.induce (bridgeSide G p x)ᶜ)
      ⟨p, bridgeSide_self⟩ ⟨x, bridgeSide_other hb⟩ ≃g G := by
  classical
  refine { toEquiv := Equiv.Set.sumCompl (bridgeSide G p x), map_rel_iff' := ?_ }
  rintro (a|b) (c|d)
  · exact Iff.rfl
  · change G.Adj a.val d.val ↔ a = ⟨p, bridgeSide_self⟩ ∧ d = ⟨x, bridgeSide_other hb⟩
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact bridgeSide_cross hc hb a.property d.property
  · change G.Adj b.val c.val ↔ c = ⟨p, bridgeSide_self⟩ ∧ b = ⟨x, bridgeSide_other hb⟩
    rw [adj_comm, Subtype.ext_iff, Subtype.ext_iff]
    exact bridgeSide_cross hc hb c.property b.property
  · exact Iff.rfl

theorem bridgeSplitIso_inl (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (z : bridgeSide G p x) : bridgeSplitIso hc hb (inl z) = z.val := rfl

theorem bridgeSplitIso_inr (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (z : ((bridgeSide G p x)ᶜ : Set V)) : bridgeSplitIso hc hb (inr z) = z.val := rfl

/-- Any walk avoiding the bridge stays on the side of its initial vertex. -/
theorem bridgeSide_support (hu : u ∈ bridgeSide G p x) (w : G.Walk u v)
    (hw : s(p,x) ∉ w.edges) : ∀ z ∈ w.support, z ∈ bridgeSide G p x := by
  classical
  intro z hz
  have h : (G.deleteEdges {s(p,x)}).Reachable p u := hu
  exact h.trans (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨w.takeUntil z hz, fun h' ↦ hw (w.edges_takeUntil_subset_edges hz h')⟩)

/-- A trail between vertices on the p-side cannot make a detour across the bridge. -/
theorem bridgeSide_trail (hb : G.IsBridge s(p,x))
    (hu : u ∈ bridgeSide G p x) (hv : v ∈ bridgeSide G p x)
    {w : G.Walk u v} (hw : w.IsTrail) : s(p,x) ∉ w.edges :=
  hw.not_mem_edges_of_not_reachable
    (fun e ↦ isBridge_iff.mp hb ((show (G.deleteEdges {s(p,x)}).Reachable p u from hu).trans e))
    (fun e ↦ isBridge_iff.mp hb ((show (G.deleteEdges {s(p,x)}).Reachable p v from hv).trans e))

/-- Each side is isometric in the initial graph. -/
theorem bridgeSide_dist (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (a b : bridgeSide G p x) :
    (G.induce (bridgeSide G p x)).dist a b = G.dist a.val b.val := by
  let S := bridgeSide G p x
  apply le_antisymm
  · obtain ⟨w, hw, hlen⟩ := hc.exists_path_of_dist a.val b.val
    have he := bridgeSide_trail hb a.property b.property hw.isTrail
    have hs := bridgeSide_support a.property w he
    have h := dist_le (w.induce S hs)
    rw [← Walk.length_map (Embedding.induce S).toHom,
      Walk.map_induce] at h
    exact h.trans_eq hlen
  · obtain ⟨w, hlen⟩ := (bridgeSide_connected G p x).exists_walk_length_eq_dist a b
    have h := dist_le (w.map (Embedding.induce S).toHom)
    rw [Walk.length_map, hlen] at h
    exact h

/-- Orient the bridge so that every vertex of a specified avoiding walk lies on the first side. -/
theorem bridgeSide_orient (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (w : G.Walk u v) (hw : s(p,x) ∉ w.edges) :
    ∃ p' x', s(p',x') = s(p,x) ∧ ∀ z ∈ w.support, z ∈ bridgeSide G p' x' := by
  by_cases h : u ∈ bridgeSide G p x
  · exact ⟨p, x, rfl, bridgeSide_support h w hw⟩
  have h' : u ∈ bridgeSide G x p := (bridgeSide_compl hc hb) ▸
    (show u ∈ (bridgeSide G p x)ᶜ from h)
  exact ⟨x, p, Sym2.eq_swap, bridgeSide_support h' w (by rwa [Sym2.eq_swap])⟩

/-- In particular the original diametral pair survives in the first induced graph. -/
theorem bridgeSide_pair (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (w : G.Walk u v) (hw : s(p,x) ∉ w.edges) {d : ℕ} (hd : G.dist u v = d) :
    ∃ p' x', s(p',x') = s(p,x) ∧ G.IsBridge s(p',x') ∧
      ∃ a b : bridgeSide G p' x', a.val = u ∧ b.val = v ∧
        (G.induce (bridgeSide G p' x')).dist a b = d := by
  obtain ⟨p', x', he, hs⟩ := bridgeSide_orient hc hb w hw
  have hb' : G.IsBridge s(p',x') := he.symm ▸ hb
  exact ⟨p', x', he, hb', ⟨u, hs u (by simp)⟩, ⟨v, hs v (by simp)⟩, rfl, rfl,
    (bridgeSide_dist hc hb' _ _).trans hd⟩

/-- Unless x is a leaf, its component after the deletion is nontrivial. -/
theorem bridgeSide_compl_nontrivial (hc : G.Connected) (hb : G.IsBridge s(p,x))
    (hx : ¬ (G.neighborSet x).Subsingleton) : Nontrivial ((bridgeSide G p x)ᶜ : Set V) := by
  obtain ⟨y, hy, hn⟩ : ∃ y, G.Adj x y ∧ y ≠ p := by
    by_contra! h
    exact hx (fun _ hu _ hv ↦ (h _ hu).trans (h _ hv).symm)
  have hy' : y ∈ (bridgeSide G p x)ᶜ :=
    fun h ↦ hn ((bridgeSide_cross hc hb h (bridgeSide_other hb)).mp hy.symm).1
  exact ⟨⟨⟨y, hy'⟩, ⟨x, bridgeSide_other hb⟩, fun e ↦
    hy.ne (congrArg Subtype.val e.symm)⟩⟩

theorem bridgeSide_nontrivial_of_dist (a b : bridgeSide G p x) (h : 0 < G.dist a.val b.val) :
    Nontrivial (bridgeSide G p x) :=
  ⟨a, b, fun e ↦ by rw [e, dist_self] at h; exact (Nat.lt_irrefl _ h)⟩

end Diameter102.Graph
