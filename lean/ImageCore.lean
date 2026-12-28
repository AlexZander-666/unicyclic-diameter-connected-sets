import Border

/-! # A connected unicyclic subgraph of a unicyclic graph is induced -/

namespace Diameter102.Graph
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}

/-- An edge absent from the image cannot lie on the unique cycle, since there
already is a cycle entirely inside the image. -/
theorem imageCore_bridge (hG : OneCycle G) (hK : OneCycle K)
    (f : K →g G) (hf : Function.Injective f) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hout : ∀ t ∈ K.edgeSet, Sym2.map f t ≠ e) : G.IsBridge e := by
  obtain ⟨_, w, hw, _⟩ := hK
  apply (bridge_iff_off hG (w.map f) (hw.map hf) he).mpr
  rw [Walk.edges_map, List.mem_map]
  exact fun ⟨t, ht, hh⟩ ↦ hout t (w.edges_subset_edgeSet ht) hh

/-- Every edge with an endpoint outside the image is a bridge. -/
theorem imageCore_outer_bridge (hG : OneCycle G) (hK : OneCycle K)
    (f : K →g G) (hf : Function.Injective f) {x y : V} (hy : y ∉ Set.range f)
    (hxy : G.Adj x y) : G.IsBridge s(x,y) := by
  refine imageCore_bridge hG hK f hf hxy ?_
  rintro ⟨u, v⟩ _ h
  change s(f u, f v) = s(x,y) at h
  rcases Sym2.eq_iff.mp h with h|h
  · exact hy ⟨v, h.2⟩
  · exact hy ⟨u, h.1⟩

/-- There can be no extra chord inside the image. Such a chord would be a bridge,
even though a mapped walk in the connected source avoids the chord. -/
theorem imageCore_adj_iff (hG : OneCycle G) (hc : K.Connected) (hK : OneCycle K)
    (f : K →g G) (hf : Function.Injective f) {x y : W} : G.Adj (f x) (f y) ↔ K.Adj x y := by
  refine ⟨fun he ↦ ?_, fun h ↦ f.map_rel h⟩
  by_contra h
  have hout : ∀ t ∈ K.edgeSet, Sym2.map f t ≠ s(f x, f y) := by
    intro t ht hh
    have eq : t = s(x,y) := Sym2.map.injective hf hh
    subst t
    exact h ht
  have hb := imageCore_bridge hG hK f hf he hout
  obtain ⟨w⟩ := hc x y
  have hw := isBridge_iff_forall_walk_mem_edges.mp hb (w.map f)
  rw [Walk.edges_map, List.mem_map] at hw
  exact (show ¬ ∃ t ∈ w.edges, Sym2.map f t = s(f x, f y) from
    fun ⟨t, ht, hh⟩ ↦ hout t (w.edges_subset_edgeSet ht) hh) hw

/-- The inverse of the original injection, restricted to its range. -/
noncomputable def imageCoreIso (hG : OneCycle G) (hc : K.Connected) (hK : OneCycle K)
    (f : K →g G) (hf : Function.Injective f) : G.induce (Set.range f) ≃g K :=
  RelIso.symm
    { toEquiv := Equiv.ofInjective f hf
      map_rel_iff' := fun {_ _} ↦ imageCore_adj_iff hG hc hK f hf }

theorem imageCoreIso_symm_apply (hG : OneCycle G) (hc : K.Connected) (hK : OneCycle K)
    (f : K →g G) (hf : Function.Injective f) (x : W) :
    (imageCoreIso hG hc hK f hf).symm x = ⟨f x, x, rfl⟩ := rfl

/-- Reachability inside the image survives deletion of any edge pointing outside it. -/
theorem imageCore_reach (hc : K.Connected) (f : K →g G)
    {p x y : V} (hp : p ∈ Set.range f) (hx : x ∉ Set.range f) (hy : y ∈ Set.range f) :
    (G.deleteEdges {s(p,x)}).Reachable p y := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hy
  let g : K →g G.deleteEdges {s(f i,x)} :=
    ⟨f, fun {u v} huv ↦ deleteEdges_adj.mpr ⟨f.map_rel huv, fun h ↦ by
      rcases Sym2.eq_iff.mp (show s(f u, f v) = s(f i,x) from h) with h|h
      · exact hx ⟨v, h.2⟩
      · exact hx ⟨u, h.1⟩⟩⟩
  exact (hc i j).map g

/-- When a diametral pair lies in the image, the no-branch criterion forces
every vertex outside the image to be a leaf. -/
theorem imageCore_leaves {d : ℕ} (hc : G.Connected) (hG : OneCycle G)
    (hk : K.Connected) (hK : OneCycle K) (f : K →g G) (hf : Function.Injective f)
    (hb : NoBranch G d) {u v : V} (hu : u ∈ Set.range f) (hv : v ∈ Set.range f)
    (hpair : G.dist u v = d) : ∀ x ∉ Set.range f, (G.neighborSet x).Subsingleton := by
  refine leaves_out hc ⟨u, hu⟩ ?_
  intro p hp x hx he
  exact hb p x u v he (imageCore_outer_bridge hG hK f hf hx he) hpair
    (imageCore_reach hk f hp hx hu) (imageCore_reach hk f hp hx hv)

end Diameter102.Graph
