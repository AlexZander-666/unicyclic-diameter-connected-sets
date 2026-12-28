import Target

/-! # Distances in the equal-arc models with positive tails -/

namespace Diameter102.Graph

open SimpleGraph

variable {n d a q : ℕ}

/-- A segment of the original path supplies both reachability and a distance bound. -/
theorem model_path {j l : ℕ} {x y : Fin n} (hxy : x.val ≤ y.val) (hy : y.val ≤ d) :
    (model n d a j l).Reachable x y ∧ (model n d a j l).dist x y ≤ y.val - x.val := by
  induction h : y.val - x.val generalizing y with
  | zero =>
    have : y = x := Fin.ext (by omega)
    subst y
    exact ⟨Reachable.rfl, by simp⟩
  | succ k ih =>
    let z : Fin n := ⟨y.val-1, by omega⟩
    have hz : z.val = y.val-1 := rfl
    have e : (model n d a j l).Adj z y :=
      ⟨by omega, Or.inl (Or.inl ⟨by omega, hy⟩)⟩
    obtain ⟨hr, hd⟩ := ih (y := z) (by omega) (by omega) (by omega)
    refine ⟨hr.trans e.reachable, ?_⟩
    exact (hr.dist_triangle_left y).trans (Nat.add_le_add hd (dist_eq_one_iff_adj.mpr e).le)

/-- For q = 2 or 3, every vertex off the path has a neighbour in its interior.
The bound on its distance to this neighbour fits into either end of the path. -/
theorem model_near_path (hn : d+q ≤ n) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (ha : 0 < a) (hb : a+q < d) (x : Fin n) :
    let G := model n d a q q
    ∃ p : Fin n, p.val ≤ d ∧ G.Reachable x p ∧ G.dist x p ≤ p.val ∧
      G.dist x p + p.val ≤ d := by
  dsimp only
  by_cases hx : x.val ≤ d
  · exact ⟨x, hx, Reachable.rfl, by simp, by simpa using hx⟩
  suffices ∃ p : Fin n, 0 < p.val ∧ p.val < d ∧ (model n d a q q).Adj x p by
    obtain ⟨p, hp, hp', e⟩ := this
    obtain hd := dist_eq_one_iff_adj.mpr e
    exact ⟨p, hp'.le, e.reachable, hd.le.trans hp, by omega⟩
  by_cases he : x.val = d+1 ∨ d+q ≤ x.val
  · let p : Fin n := ⟨a, by omega⟩
    have hp : p.val = a := rfl
    refine ⟨p, ha, by omega, ?_⟩
    simp only [model, fromRel_adj, ne_eq, Fin.ext_iff]
    omega
  · let p : Fin n := ⟨a+q, by omega⟩
    have hp : p.val = a+q := rfl
    refine ⟨p, by omega, hb, ?_⟩
    simp only [model, fromRel_adj, ne_eq, Fin.ext_iff]
    omega

theorem model_reachable_dist (hn : d+q ≤ n) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (ha : 0 < a) (hb : a+q < d) (x y : Fin n) :
    (model n d a q q).Reachable x y ∧ (model n d a q q).dist x y ≤ d := by
  obtain ⟨p, hp, hx, hx₁, hx₂⟩ := model_near_path hn hq hq' ha hb x
  obtain ⟨r, hr, hy, hy₁, hy₂⟩ := model_near_path hn hq hq' ha hb y
  have h₁ := hx.dist_triangle_left y
  have h₂ := hy.symm.dist_triangle_right p
  rw [dist_comm (u := r) (v := y)] at h₂
  rcases le_total p.val r.val with h|h
  · obtain ⟨hpr, hl⟩ := model_path (a := a) (j := q) (l := q) h hr
    exact ⟨(hx.trans hpr).trans hy.symm, by omega⟩
  · obtain ⟨hrp, hl⟩ := model_path (a := a) (j := q) (l := q) h hp
    rw [dist_comm] at hl
    exact ⟨(hx.trans hrp.symm).trans hy.symm, by omega⟩

theorem model_connected (hn : d+q ≤ n) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (ha : 0 < a) (hb : a+q < d) : (model n d a q q).Connected :=
  (connected_iff _).mpr ⟨fun x y ↦ (model_reachable_dist hn hq hq' ha hb x y).1,
    ⟨⟨0, by omega⟩⟩⟩

/-- The parallel arc projects onto its equal-length segment of the base path.
All leaves project to their common neighbour. -/
def modelLevel (d a q : ℕ) (x : Fin n) : ℕ :=
  if x.val ≤ d then x.val else if x.val < d+q then a+(x.val-d) else a

theorem modelLevel_edge (hq : 2 ≤ q) (ha : a+q ≤ d) {x y : Fin n}
    (e : (model n d a q q).Adj x y) : modelLevel d a q y ≤ modelLevel d a q x + 1 := by
  simp only [model, fromRel_adj, ne_eq, Fin.ext_iff] at e
  unfold modelLevel
  split_ifs <;> omega

theorem modelLevel_walk (hq : 2 ≤ q) (ha : a+q ≤ d) {x y : Fin n}
    (p : (model n d a q q).Walk x y) :
    modelLevel d a q y ≤ modelLevel d a q x + p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [Walk.length_cons]
    have := modelLevel_edge hq ha e
    omega

/-- No walk in the model shortens a segment of the original path. -/
theorem model_path_dist (hq : 2 ≤ q) (ha : a+q ≤ d)
    {x y : Fin n} (hxy : x.val ≤ y.val) (hy : y.val ≤ d) :
    (model n d a q q).dist x y = y.val - x.val := by
  obtain ⟨hr, hu⟩ := model_path (a := a) (j := q) (l := q) hxy hy
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hl := modelLevel_walk hq ha p
  simp only [modelLevel, if_pos (hxy.trans hy), if_pos hy] at hl
  omega

/-- For either allowed short arc and positive tails the two original endpoints
realise the diameter, independently of the number of pendant vertices. -/
theorem model_diam (hn : d+q ≤ n) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (ha : 0 < a) (hb : a+q < d) : (model n d a q q).diam = d := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨d, by omega⟩
  let : Nonempty (Fin n) := ⟨x⟩
  have hc := model_connected hn hq hq' ha hb
  apply le_antisymm
  · obtain ⟨u, v, he⟩ := (model n d a q q).exists_dist_eq_diam
    exact he ▸ (model_reachable_dist hn hq hq' ha hb u v).2
  · have hd := model_path_dist (x := x) (y := y) hq hb.le (Nat.zero_le d) le_rfl
    change (model n d a q q).dist x y = d - 0 at hd
    rw [Nat.sub_zero] at hd
    exact hd.ge.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hc))

theorem model_connected_diam (hn : d+q ≤ n) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (ha : 0 < a) (hb : a+q < d) :
    (model n d a q q).Connected ∧ (model n d a q q).diam = d :=
  ⟨model_connected hn hq hq' ha hb, model_diam hn hq hq' ha hb⟩

theorem S_connected_diam (hd : 25 ≤ d) (hn : d+3 ≤ n) :
    (S n d).Connected ∧ (S n d).diam = d :=
  model_connected_diam hn (by decide) (by decide) (by omega) (by omega)

theorem T_connected_diam (hd : 25 ≤ d) (hn : d+3 ≤ n) :
    (T n d).Connected ∧ (T n d).diam = d :=
  model_connected_diam hn (by decide) (by decide) (by omega) (by omega)

theorem Four_connected_diam (hd : 25 ≤ d) (hn : d+2 ≤ n) :
    (Four n d).Connected ∧ (Four n d).diam = d :=
  model_connected_diam hn (by decide) (by decide) (by omega) (by omega)

end Diameter102.Graph
