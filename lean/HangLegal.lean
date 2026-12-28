import Move

/-! # Pendant extension preserves the unique cycle and all old distances. -/

open SimpleGraph Sum

namespace Diameter102.Graph

variable {V : Type} (G : SimpleGraph V) (r : V) (k : ℕ)

def coreHom : G →g hang G r k := ⟨inl, fun {_ _} h ↦ h⟩

private theorem adj_leaf {z : V ⊕ Fin k} {i : Fin k}
    (h : (hang G r k).Adj (inr i) z) : z = inl r := by
  cases z with
  | inl x => exact congrArg inl (show x = r from h)
  | inr j => exact False.elim h

private def oldSet (V : Type) (k : ℕ) : Set (V ⊕ Fin k)
  | inl _ => True
  | inr _ => False

private theorem cycle_old {z : V ⊕ Fin k} (p : (hang G r k).Walk z z) (hp : p.IsCycle) :
    ∀ x ∈ p.support, x ∈ oldSet V k := by
  classical
  rintro (x | i) hx
  · exact trivial
  · have hc := hp.rotate hx
    exact hc.snd_ne_penultimate ((adj_leaf G r k (Walk.adj_snd hc.not_nil)).trans
      (adj_leaf G r k (Walk.adj_penultimate hc.not_nil).symm).symm)

private def back : ((hang G r k).induce (oldSet V k)) →g G where
  toFun
    | ⟨inl x, _⟩ => x
    | ⟨inr _, h⟩ => False.elim h
  map_rel' := by
    rintro ⟨x | i, hx⟩ ⟨y | j, hy⟩ h
    · exact h
    · exact False.elim hy
    · exact False.elim hx
    · exact False.elim hx

private theorem lift_cycle {z : V ⊕ Fin k} (p : (hang G r k).Walk z z) (hp : p.IsCycle) :
    ∃ (x : V) (q : G.Walk x x), q.IsCycle ∧ p.edges = (q.map (coreHom G r k)).edges := by
  let t := p.induce _ (cycle_old G r k p hp)
  let e := (Embedding.induce (G := hang G r k) (oldSet V k)).toHom
  have he : t.map e = p := Walk.map_induce p _
  have ht : t.IsCycle := Walk.IsCycle.of_map (he.symm ▸ hp)
  have hf : (coreHom G r k).comp (back G r k) = e := by
    ext ⟨x | i, hx⟩
    · rfl
    · exact False.elim hx
  have hi : Function.Injective (back G r k) := by
    intro x y h
    apply Subtype.ext
    change e x = e y
    rw [← hf]
    exact congrArg (coreHom G r k) h
  refine ⟨_, t.map (back G r k), ht.map hi, ?_⟩
  rw [Walk.map_map]
  exact (congrArg Walk.edges he).symm.trans (congrArg (fun f ↦ (t.map f).edges) hf.symm)

theorem oneCycle_hang (h : OneCycle G) : OneCycle (hang G r k) := by
  obtain ⟨u, c, hc, hu⟩ := h
  refine ⟨_, c.map (coreHom G r k), hc.map inl_injective, ?_⟩
  intro z p hp d
  obtain ⟨x, q, hq, he⟩ := lift_cycle G r k p hp
  rw [he, Walk.edges_map, Walk.edges_map, List.mem_map, List.mem_map]
  simp only [hu x q hq]

theorem connected_hang (h : G.Connected) : (hang G r k).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨inl r, ?_⟩
  rintro (x | i)
  · exact (h r x).map (coreHom G r k)
  · exact Adj.reachable (show r = r from rfl)

private def retract : V ⊕ Fin k → V := Sum.elim id (fun _ ↦ r)

private theorem retract_length (h : G.Connected) {x y : V ⊕ Fin k}
    (p : (hang G r k).Walk x y) :
    G.dist (retract r k x) (retract r k y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have huv' : G.dist (retract r k u) (retract r k v) ≤ 1 := by
      cases u with
      | inl a =>
        cases v with
        | inl b => exact (dist_eq_one_iff_adj.mpr (show G.Adj a b from huv)).le
        | inr i => obtain rfl : a = r := huv; exact dist_self.le.trans (Nat.zero_le 1)
      | inr i =>
        rw [adj_leaf G r k huv]
        exact dist_self.le.trans (Nat.zero_le 1)
    exact h.dist_triangle.trans ((Nat.add_le_add huv' ih).trans_eq (Nat.add_comm _ _))

theorem dist_hang_core (h : G.Connected) (x y : V) :
    (hang G r k).dist (inl x) (inl y) = G.dist x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist x y
    exact (dist_le (p.map (coreHom G r k))).trans_eq ((p.length_map _).trans hp)
  · obtain ⟨p, hp⟩ := (connected_hang G r k h).exists_walk_length_eq_dist (inl x) (inl y)
    exact (retract_length G r k h p).trans_eq hp

theorem dist_hang_leaf (h : G.Connected) (i : Fin k) (x : V) :
    (hang G r k).dist (inr i) (inl x) = G.dist r x + 1 := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist r x
    have hadj : (hang G r k).Adj (inr i) (inl r) := rfl
    exact (dist_le (Walk.cons hadj (p.map (coreHom G r k)))).trans_eq
      (congrArg (· + 1) ((p.length_map _).trans hp))
  · obtain ⟨p, hp⟩ := (connected_hang G r k h).exists_walk_length_eq_dist (inr i) (inl x)
    obtain ⟨w, hw, q, rfl⟩ := p.exists_eq_cons_of_ne (by simp)
    obtain rfl := adj_leaf G r k hw
    rw [← hp, Walk.length_cons]
    exact Nat.add_le_add_right (retract_length G r k h q) _

theorem connected_hang_iff : (hang G r k).Connected ↔ G.Connected := by
  refine ⟨fun h ↦ (connected_iff _).mpr ⟨?_, ⟨r⟩⟩, connected_hang G r k⟩
  intro x y
  rw [reachable_iff_reflTransGen]
  have h' := (reachable_iff_reflTransGen _ _).mp (h (inl x) (inl y))
  refine Relation.ReflTransGen.lift' (retract r k) ?_ _ _ h'
  rintro (u | i) (v | j) e
  · exact Relation.ReflTransGen.single (show G.Adj u v from e)
  · obtain rfl : u = r := e
    exact .refl
  · obtain rfl : v = r := e
    exact .refl
  · exact False.elim e

theorem oneCycle_hang_iff : OneCycle (hang G r k) ↔ OneCycle G := by
  refine ⟨?_, oneCycle_hang G r k⟩
  rintro ⟨z, c, hc, h⟩
  obtain ⟨u, p, hp, he⟩ := lift_cycle G r k c hc
  refine ⟨u, p, hp, fun v q hq d ↦ ?_⟩
  let f := Sym2.map (coreHom G r k)
  have hi : Function.Injective f := by
    apply Function.LeftInverse.injective (g := Sym2.map (retract r k))
    intro a
    induction a with
    | _ a b => rfl
  have hh := h _ _ (hq.map (f := coreHom G r k) inl_injective) (f d)
  rw [he, Walk.edges_map, Walk.edges_map] at hh
  exact (List.mem_map_of_injective hi).symm.trans
    (hh.trans (List.mem_map_of_injective hi))

variable [Finite V]

private theorem dist_bound {U : Type} [Finite U] {F : SimpleGraph U}
    (h : F.Connected) (x y : U) : F.dist x y ≤ F.diam := by
  have : Nonempty U := h.nonempty
  exact dist_le_diam (connected_iff_ediam_ne_top.mp h)

theorem diam_le_hang (h : G.Connected) : G.diam ≤ (hang G r k).diam := by
  have : Nonempty V := ⟨r⟩
  obtain ⟨x, y, he⟩ := exists_dist_eq_diam (G := G)
  rw [← he, ← dist_hang_core G r k h]
  exact dist_bound (connected_hang G r k h) _ _

theorem root_bound_hang (h : G.Connected) (hk : 0 < k) (x : V) :
    G.dist r x + 1 ≤ (hang G r k).diam := by
  rw [← dist_hang_leaf G r k h ⟨0, hk⟩]
  exact dist_bound (connected_hang G r k h) _ _

theorem diam_hang_le (h : G.Connected) {d : ℕ} (hd : 2 ≤ d) (hD : G.diam ≤ d)
    (hr : ∀ x, G.dist r x + 1 ≤ d) : (hang G r k).diam ≤ d := by
  have : Nonempty (V ⊕ Fin k) := ⟨inl r⟩
  obtain ⟨x | i, y | j, he⟩ := exists_dist_eq_diam (G := hang G r k) <;> rw [← he]
  · rw [dist_hang_core G r k h]
    exact (dist_bound h _ _).trans hD
  · rw [dist_comm, dist_hang_leaf G r k h]
    exact hr x
  · rw [dist_hang_leaf G r k h]
    exact hr y
  · refine ((connected_hang G r k h).dist_triangle (v := inl r)).trans ?_
    rw [dist_hang_leaf G r k h, dist_comm (u := inl r), dist_hang_leaf G r k h,
      dist_self]
    exact hd

theorem eligible_hang {d : ℕ} (h : Eligible G d) (hd : 2 ≤ d)
    (hr : ∀ x, G.dist r x + 1 ≤ d) : Eligible (hang G r k) d :=
  ⟨connected_hang G r k h.1, oneCycle_hang G r k h.2.1,
    le_antisymm (diam_hang_le G r k h.1 hd h.2.2.le hr)
      (h.2.2.ge.trans (diam_le_hang G r k h.1))⟩

variable (x y : V) (a b : ℕ)

/-- Strip both occupied roots and recover the individual eccentricity bounds. -/
theorem consolidate_bounds {d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Eligible (hang (hang G x a) (inl y) b) d) :
    G.Connected ∧ OneCycle G ∧ G.diam ≤ d ∧
      (∀ z, G.dist x z + 1 ≤ d) ∧ (∀ z, G.dist y z + 1 ≤ d) := by
  have hx := (connected_hang_iff _ _ _).mp h.1
  have hG := (connected_hang_iff _ _ _).mp hx
  have hc := (oneCycle_hang_iff _ _ _).mp ((oneCycle_hang_iff _ _ _).mp h.2.1)
  have hd' := (diam_le_hang _ (inl y) b hx).trans_eq h.2.2
  refine ⟨hG, hc, (diam_le_hang G x a hG).trans hd',
    fun z ↦ (root_bound_hang G x a hG ha z).trans hd', fun z ↦ ?_⟩
  rw [← dist_hang_core G x a hG y z]
  exact (root_bound_hang _ _ b hx hb _).trans_eq h.2.2

/-- Both consolidations have the same order as the split graph. -/
theorem consolidate_order :
    Nat.card ((V ⊕ Fin a) ⊕ Fin b) = Nat.card (V ⊕ Fin (a+b)) := by
  simp only [Nat.card_sum, Nat.card_fin, add_assoc]

/-- If each root was already used, either consolidation preserves connectedness
and the unique cycle, and cannot increase the diameter above d. -/
theorem consolidate_le {d : ℕ} (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (h : Eligible (hang (hang G x a) (inl y) b) d) :
    ∀ z, z = x ∨ z = y →
      (hang G z (a+b)).Connected ∧ OneCycle (hang G z (a+b)) ∧
        (hang G z (a+b)).diam ≤ d := by
  obtain ⟨hg, hc, hD, hx, hy⟩ := consolidate_bounds G x y a b ha hb h
  intro z hz
  refine ⟨connected_hang _ _ _ hg, oneCycle_hang _ _ _ hc, diam_hang_le _ _ _ hg hd hD ?_⟩
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

/-- The old diametral pair surviving in G ensures equality of diameters.
No eccentricity bound has to be supplied for either root. -/
theorem move_eligible {d : ℕ} (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b) (hne : x ≠ y)
    (h : Eligible (hang (hang G x a) (inl y) b) d) (hD : d ≤ G.diam) :
    ∃ z, (z = x ∨ z = y) ∧ Eligible (hang G z (a+b)) d ∧
      count (hang (hang G x a) (inl y) b) < count (hang G z (a+b)) := by
  have hg := (consolidate_bounds G x y a b ha hb h).1
  have legal : ∀ z, z = x ∨ z = y → Eligible (hang G z (a+b)) d := by
    intro z hz
    obtain ⟨hc, hu, he⟩ := consolidate_le G x y a b hd ha hb h z hz
    exact ⟨hc, hu, le_antisymm he (hD.trans (diam_le_hang _ _ _ hg))⟩
  rcases move_count G x y a b hne ha hb with hy | hx
  · exact ⟨y, .inr rfl, legal _ (.inr rfl), hy⟩
  · exact ⟨x, .inl rfl, legal _ (.inl rfl), hx⟩

/-- A pair of old vertices realizing d supplies exactly the lower bound in move_eligible. -/
theorem move_eligible_pair {d : ℕ} (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b) (hne : x ≠ y)
    (h : Eligible (hang (hang G x a) (inl y) b) d) (u v : V)
    (hpair : (hang (hang G x a) (inl y) b).dist (inl (inl u)) (inl (inl v)) = d) :
    ∃ z, (z = x ∨ z = y) ∧ Eligible (hang G z (a+b)) d ∧
      count (hang (hang G x a) (inl y) b) < count (hang G z (a+b)) := by
  have hg := (consolidate_bounds G x y a b ha hb h).1
  rw [dist_hang_core _ _ _ (connected_hang G x a hg), dist_hang_core G x a hg] at hpair
  exact move_eligible G x y a b hd ha hb hne h (hpair.ge.trans (dist_bound hg u v))

theorem eligible_hang_zero_iff {d : ℕ} : Eligible (hang G r 0) d ↔ Eligible G d := by
  unfold Eligible
  rw [connected_hang_iff, oneCycle_hang_iff]
  refine and_congr_right fun h ↦ ?_
  have : Nonempty (V ⊕ Fin 0) := ⟨inl r⟩
  have he : (hang G r 0).diam = G.diam := by
    refine le_antisymm ?_ (diam_le_hang G r 0 h)
    obtain ⟨u | i, v | j, he⟩ := exists_dist_eq_diam (G := hang G r 0)
    · rw [← he, dist_hang_core G r 0 h]
      exact dist_bound h _ _
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  rw [he]

end Diameter102.Graph
