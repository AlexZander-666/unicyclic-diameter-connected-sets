import PullCounts
import EdgeCount
import Mathlib.Data.Finite.Sum

/-! # Legality of pulling a bridge

Identifying the two endpoints and using the vacated label for a pendant
vertex preserves the order and edge count. The old left side is isometric,
and no distance can exceed the old diameter.
-/

open SimpleGraph Sum Diameter102.Graph

namespace Diameter102.Pull

variable {V W : Type}

variable (D : SimpleGraph V) (E : SimpleGraph W) (p : V) (x : W)

open scoped Classical

private def rightOther : V ⊕ W → Prop
  | inl _ => False
  | inr y => y ≠ x

private noncomputable def alter (u v : V ⊕ W) : V ⊕ W :=
  if rightOther x v then Equiv.swap (inl p) (inr x) u else u

private noncomputable def edgeShift : Sym2 (V ⊕ W) → Sym2 (V ⊕ W) :=
  Sym2.lift ⟨fun u v ↦ s(alter p x u v, alter p x v u), fun _ _ ↦ Sym2.eq_swap⟩

private theorem alter_mem (u v : V ⊕ W) :
    rightOther x (alter p x u v) ↔ rightOther x u := by
  unfold alter
  split
  · rw [Equiv.swap_apply_def]
    split_ifs with h h'
    · rw [h]
      simp [rightOther]
    · rw [h']
      simp [rightOther]
    · rfl
  · rfl

private theorem alter_twice (u v : V ⊕ W) :
    alter p x (alter p x u v) (alter p x v u) = u := by
  by_cases h : rightOther x v
  · rw [alter, if_pos ((alter_mem p x v u).mpr h), alter, if_pos h]
    simp
  · rw [alter, if_neg (mt (alter_mem p x v u).mp h), alter, if_neg h]

private theorem edgeShift_pair (u v : V ⊕ W) :
    edgeShift p x s(u,v) = s(alter p x u v, alter p x v u) := rfl

private theorem edgeShift_inv : Function.Involutive (edgeShift p x) := by
  rintro ⟨u,v⟩
  rw [edgeShift_pair, edgeShift_pair, alter_twice, alter_twice]

private theorem edgeShift_adj (u v : V ⊕ W) :
    (original D E p x).Adj u v ↔ (moved D E p x).Adj (alter p x u v) (alter p x v u) := by
  rcases u with u | u <;> rcases v with v | v
  · simp [original, moved, alter, rightOther]
  · by_cases h : u = p <;> by_cases k : v = x <;>
      simp [original, moved, alter, rightOther, Equiv.swap_apply_def, h, k]
  · by_cases h : u = x <;> by_cases k : v = p <;>
      simp [original, moved, alter, rightOther, Equiv.swap_apply_def, h, k]
  · by_cases h : u = x <;> by_cases k : v = x <;>
      simp [original, moved, alter, rightOther, Equiv.swap_apply_def, h, k]
    exact adj_comm _ _ _

/-- Exchange p and x only in edges meeting the right side outside x.
The induced involution on unordered pairs also handles the bridge itself. -/
theorem moved_edges :
    Nat.card (moved D E p x).edgeSet = Nat.card (original D E p x).edgeSet := by
  let e : Equiv.Perm (Sym2 (V ⊕ W)) :=
    ⟨edgeShift p x, edgeShift p x, edgeShift_inv p x, edgeShift_inv p x⟩
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e ?_
  rintro ⟨u,v⟩
  exact edgeShift_adj D E p x u v

private noncomputable def fold : V ⊕ W → V ⊕ W
  | inl u => inl u
  | inr w => if w = x then inl p else inr w

private def side : V ⊕ W → Bool
  | inl _ => false
  | inr _ => true

private theorem fold_step {u v : V ⊕ W} (h : (original D E p x).Adj u v) :
    (side u = side v ∧ (moved D E p x).Adj (fold p x u) (fold p x v)) ∨
      fold p x u = fold p x v := by
  rcases u with u | u <;> rcases v with v | v
  · exact Or.inl ⟨rfl, h⟩
  · obtain ⟨rfl,rfl⟩ : u = p ∧ v = x := h
    exact Or.inr (by simp [fold])
  · obtain ⟨rfl,rfl⟩ : v = p ∧ u = x := h
    exact Or.inr (by simp [fold])
  · have e : E.Adj u v := h
    refine Or.inl ⟨rfl, ?_⟩
    by_cases hu : u = x
    · subst u
      simp [fold, moved, e.ne.symm, e]
    by_cases hv : v = x
    · subst v
      simp [fold, moved, hu, e.symm]
    simp [fold, moved, hu, hv, e]

private theorem fold_reachable {u v} (h : (original D E p x).Reachable u v) :
    (moved D E p x).Reachable (fold p x u) (fold p x v) := by
  rw [reachable_iff_reflTransGen] at h ⊢
  refine Relation.ReflTransGen.lift' (fold p x) ?_ _ _ h
  intro a b e
  rcases fold_step D E p x e with ⟨_, h⟩ | h
  · exact .single h
  · change Relation.ReflTransGen _ (fold p x a) (fold p x b)
    rw [h]

theorem moved_connected (h : (original D E p x).Connected) :
    (moved D E p x).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨inl p, ?_⟩
  rintro (u | w)
  · exact fold_reachable D E p x (h (inl p) (inl u))
  · by_cases hw : w = x
    · subst w
      exact Adj.reachable (show (moved D E p x).Adj (inl p) (inr x) from ⟨rfl, Or.inl rfl⟩)
    · simpa only [fold, if_neg hw] using fold_reachable D E p x (h (inl p) (inr w))

private theorem fold_length (h : (original D E p x).Connected) {u v}
    (c : (original D E p x).Walk u v) :
    (moved D E p x).dist (fold p x u) (fold p x v) ≤ c.length ∧
      (side u ≠ side v → (moved D E p x).dist (fold p x u) (fold p x v) < c.length) := by
  have hm := moved_connected D E p x h
  induction c with
  | nil => simp
  | @cons u v w e c ih =>
    rw [Walk.length_cons]
    rcases fold_step D E p x e with ⟨hs, ha⟩ | he
    · have ht := hm.dist_triangle (u := fold p x u) (v := fold p x v) (w := fold p x w)
      rw [dist_eq_one_iff_adj.mpr ha] at ht
      refine ⟨by omega, fun hn ↦ ?_⟩
      have := ih.2 (hs ▸ hn)
      omega
    · rw [he]
      exact ⟨Nat.le_succ_of_le ih.1, fun _ ↦ Nat.lt_succ_of_le ih.1⟩

private theorem fold_dist (h : (original D E p x).Connected) (u v) :
    (moved D E p x).dist (fold p x u) (fold p x v) ≤ (original D E p x).dist u v ∧
    (side u ≠ side v →
      (moved D E p x).dist (fold p x u) (fold p x v) < (original D E p x).dist u v) := by
  obtain ⟨c,hc⟩ := h.exists_walk_length_eq_dist u v
  rw [← hc]
  exact fold_length D E p x h c

private theorem fold_or (u : V ⊕ W) : fold p x u = u ∨ u = inr x := by
  rcases u with u | u
  · exact Or.inl rfl
  by_cases h : u = x
  · exact Or.inr (congrArg inr h)
  · exact Or.inl (if_neg h)

private def project : V ⊕ W → V
  | inl u => u
  | inr _ => p

private theorem project_step {u v} (e : (moved D E p x).Adj u v) :
    D.Adj (project p u) (project p v) ∨ project p u = project p v := by
  rcases u with a | b <;> rcases v with c | d
  · exact Or.inl e
  · exact Or.inr e.1
  · exact Or.inr e.1.symm
  · exact Or.inr rfl

theorem moved_dist_left (h : (original D E p x).Connected) (u v : V) :
    (moved D E p x).dist (inl u) (inl v) = D.dist u v := by
  have hD := (original_components D E p x h).1
  apply le_antisymm
  · let f : D →g moved D E p x := ⟨inl, fun {_ _} e ↦ e⟩
    obtain ⟨c,hc⟩ := hD.exists_walk_length_eq_dist u v
    exact (dist_le (c.map f)).trans_eq ((c.length_map _).trans hc)
  · have hproj {a b} (c : (moved D E p x).Walk a b) :
        D.dist (project p a) (project p b) ≤ c.length := by
      induction c with
      | nil => simp
      | @cons a b w e c ih =>
        have he : D.dist (project p a) (project p b) ≤ 1 := by
          rcases project_step D E p x e with hadj | eq
          · exact (dist_eq_one_iff_adj.mpr hadj).le
          · simp [eq]
        exact hD.dist_triangle.trans ((Nat.add_le_add he ih).trans_eq (Nat.add_comm _ _))
    obtain ⟨c,hc⟩ := (moved_connected D E p x h).exists_walk_length_eq_dist (inl u) (inl v)
    exact (hproj c).trans_eq hc

theorem left_dist_eq (h : (original D E p x).Connected) (u v : V) :
    (moved D E p x).dist (inl u) (inl v) = (original D E p x).dist (inl u) (inl v) := by
  refine le_antisymm (fold_dist D E p x h (inl u) (inl v)).1 ?_
  rw [moved_dist_left D E p x h]
  let f : D →g original D E p x := ⟨inl, fun {_ _} e ↦ e⟩
  obtain ⟨c,hc⟩ := (original_components D E p x h).1.exists_walk_length_eq_dist u v
  exact (dist_le (c.map f)).trans_eq ((c.length_map _).trans hc)

/-- For an old left vertex, take the old right endpoint and conversely.
Every path between the endpoints used below crosses the bridge. -/
private def opposite : V ⊕ W → V ⊕ W
  | inl _ => inr x
  | inr _ => inl p

variable [Finite V] [Finite W]

private theorem bounded {U : Type} [Finite U] {G : SimpleGraph U}
    (h : G.Connected) (u v : U) : G.dist u v ≤ G.diam := by
  have : Nonempty U := h.nonempty
  exact dist_le_diam (connected_iff_ediam_ne_top.mp h)

private theorem marked_dist (h : (original D E p x).Connected) (v : V ⊕ W) :
    (moved D E p x).dist (inr x) (fold p x v) ≤ (original D E p x).diam := by
  have hs : side (opposite p x v) ≠ side v := by cases v <;> simp [opposite,side]
  have hf : fold p x (opposite p x v) = inl p := by cases v <;> simp [opposite, fold]
  have hlt := (fold_dist D E p x h (opposite p x v) v).2 hs
  rw [hf] at hlt
  have he : (moved D E p x).Adj (inr x) (inl p) := ⟨rfl, Or.inl rfl⟩
  have ht := (moved_connected D E p x h).dist_triangle
    (u := inr x) (v := inl p) (w := fold p x v)
  rw [dist_eq_one_iff_adj.mpr he, Nat.add_comm] at ht
  exact ht.trans (hlt.trans_le (bounded h _ _))

theorem moved_dist_le (h : (original D E p x).Connected) (u v : V ⊕ W) :
    (moved D E p x).dist u v ≤ (original D E p x).diam := by
  rcases fold_or p x u with hu | rfl <;> rcases fold_or p x v with hv | rfl
  · rw [← hu, ← hv]
    exact (fold_dist D E p x h u v).1.trans (bounded h _ _)
  · rw [dist_comm, ← hu]
    exact marked_dist D E p x h u
  · rw [← hv]
    exact marked_dist D E p x h v
  · simp

theorem moved_diam_le (h : (original D E p x).Connected) :
    (moved D E p x).diam ≤ (original D E p x).diam := by
  have : Nonempty (V ⊕ W) := ⟨inl p⟩
  obtain ⟨u,v,he⟩ := exists_dist_eq_diam (G := moved D E p x)
  rw [← he]
  exact moved_dist_le D E p x h u v

theorem moved_one (h : (original D E p x).Connected) (hc : OneCycle (original D E p x)) :
    OneCycle (moved D E p x) :=
  one_of_edges (moved_connected D E p x h)
    ((moved_edges D E p x).trans (edges_of_one h hc))

/-- If an original diametral pair is on the left, the operation is admissible. -/
theorem moved_eligible {d : ℕ} (h : Eligible (original D E p x) d)
    (u v : V) (hp : (original D E p x).dist (inl u) (inl v) = d) :
    Eligible (moved D E p x) d := by
  have hm := moved_connected D E p x h.1
  refine ⟨hm, moved_one D E p x h.1 h.2.1,
    le_antisymm ((moved_diam_le D E p x h.1).trans_eq h.2.2) ?_⟩
  rw [← hp, ← left_dist_eq D E p x h.1]
  exact bounded hm _ _

theorem moved_eligible_left {d : ℕ} (h : Eligible (original D E p x) d)
    (u v : V) (hp : D.dist u v = d) : Eligible (moved D E p x) d :=
  moved_eligible D E p x h u v
    (((left_dist_eq D E p x h.1 u v).symm.trans (moved_dist_left D E p x h.1 u v)).trans hp)

/-- The strict operation in the proof. A positive left diametral distance
already ensures the left side is nontrivial. -/
theorem pull_improves [Nontrivial W] {d : ℕ} (hd : 0 < d)
    (h : Eligible (original D E p x) d) (u v : V)
    (hp : (original D E p x).dist (inl u) (inl v) = d) :
    Eligible (moved D E p x) d ∧ count (original D E p x) < count (moved D E p x) := by
  have hne : u ≠ v := by
    rintro rfl
    rw [dist_self] at hp
    exact hd.ne hp
  have : Nontrivial V := ⟨u, v, hne⟩
  exact ⟨moved_eligible D E p x h u v hp, count_strict_of_connected D E p x h.1⟩

/-- Thus in a maximizing graph a bridge away from a diametral pair
can only separate off a singleton. -/
theorem right_subsingleton {d : ℕ} (hd : 0 < d) (h : Eligible (original D E p x) d)
    (u v : V) (hp : (original D E p x).dist (inl u) (inl v) = d)
    (hm : ∀ F : SimpleGraph (V ⊕ W), Eligible F d → count F ≤ count (original D E p x)) :
    Subsingleton W := by
  by_contra hn
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨he,hs⟩ := pull_improves D E p x hd h u v hp
  exact hs.not_ge (hm _ he)

end Diameter102.Pull
