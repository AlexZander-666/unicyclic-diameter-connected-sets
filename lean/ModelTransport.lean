import ModelLeaf

/-! # Transport admissibility and extremality under graph isomorphism -/

namespace Diameter102.Graph
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}

/-- Push the witnessing cycle forward and test every other cycle by pulling it back. -/
theorem OneCycle.map (hG : OneCycle G) (e : G ≃g F) : OneCycle F := by
  obtain ⟨x, c, hc, h⟩ := hG
  refine ⟨e x, c.map e.toHom, hc.map (show Function.Injective e.toHom from e.injective), ?_⟩
  intro y p hp z
  have h' := h (e.symm y) (p.map e.symm.toHom)
    (hp.map (show Function.Injective e.symm.toHom from e.symm.injective))
  have hfg (t : Sym2 W) : Sym2.map e.toHom (Sym2.map e.symm.toHom t) = t := by
    rw [Sym2.map_map]
    change Sym2.map (e ∘ e.symm) t = t
    rw [show (e ∘ e.symm) = id from funext e.apply_symm_apply, Sym2.map_id]
    rfl
  rw [Walk.edges_map, List.mem_map]
  constructor
  · intro hz
    refine ⟨Sym2.map e.symm.toHom z, (h' _).mp ?_, hfg _⟩
    rw [Walk.edges_map]
    exact List.mem_map_of_mem hz
  · rintro ⟨w, hw, rfl⟩
    have hw' := (h' w).mpr hw
    rw [Walk.edges_map, List.mem_map] at hw'
    obtain ⟨t, ht, rfl⟩ := hw'
    rwa [hfg]

theorem oneCycle_iso (e : G ≃g F) : OneCycle G ↔ OneCycle F :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

private theorem ediam_le_iso (e : G ≃g F) : G.ediam ≤ F.ediam := by
  apply ediam_le_of_edist_le
  intro u v
  apply le_trans _ (edist_le_ediam (G := F) (u := e u) (v := e v))
  refine le_iInf fun w ↦ ?_
  have hw := (w.map e.symm.toHom).edist_le
  rw [Walk.length_map] at hw
  change G.edist (e.symm (e u)) (e.symm (e v)) ≤ _ at hw
  simpa using hw

theorem diam_iso (e : G ≃g F) : G.diam = F.diam :=
  congrArg ENat.toNat (le_antisymm (ediam_le_iso e) (ediam_le_iso e.symm))

theorem eligible_iso (e : G ≃g F) (d : ℕ) : Eligible G d ↔ Eligible F d := by
  rw [Eligible, Eligible, e.connected_iff, oneCycle_iso e, diam_iso e]

theorem extremal_iso [Finite V] [Finite W] (e : G ≃g F) (d : ℕ) (t : ℤ) :
    (Eligible G d ∧ 8 * (count G : ℤ) = t) ↔ (Eligible F d ∧ 8 * (count F : ℤ) = t) := by
  rw [eligible_iso e, count_iso e]

end Diameter102.Graph
