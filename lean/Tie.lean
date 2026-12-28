import Target

namespace Diameter102.Graph
open SimpleGraph
variable {d n : ℕ}

/-- Project the second arc to the path, and collapse the pendant edges. -/
def level (d a : ℕ) (x : Fin n) : ℕ :=
  if x.val ≤ d then x.val else if x.val < d+3 then a+(x.val-d) else a

theorem level_edge {x y : Fin n} {a : ℕ} (ha : a+3 ≤ d)
    (h : (model n d a 3 3).Adj x y) : level d a y ≤ level d a x + 1 := by
  simp only [model, fromRel] at h
  unfold level
  split_ifs <;> omega

theorem path_step (F : Fin n → ℕ)
    (adj : ∀ x y, (S n d).Adj x y → F y ≤ F x + 1)
    (x y : Fin n) (hxy : x.val ≤ y.val) (hy : y.val ≤ d) :
    F y + x.val ≤ F x + y.val ∧ F x + x.val ≤ F y + y.val := by
  induction h : y.val - x.val generalizing y with
  | zero =>
    have : y = x := Fin.ext (by omega)
    subst y
    simp
  | succ k ih =>
    let z : Fin n := ⟨y.val-1, by omega⟩
    have hz : z.val = y.val-1 := rfl
    have e : (S n d).Adj z y := by
      refine ⟨by omega, Or.inl (Or.inl ⟨by omega, hy⟩)⟩
    have := ih z (by omega) (by omega) (by omega)
    have := adj z y e
    have := adj y z e.symm
    omega

theorem from_hub (hd : 25 ≤ d) (hn : n = d+5) (F : Fin n → ℕ)
    (adj : ∀ x y, (S n d).Adj x y → F y ≤ F x + 1)
    (a : Fin n) (ha : a.val = (d-1)/2) (y : Fin n) :
    F y ≤ F a + (d-a.val) := by
  by_cases hy : y.val ≤ d
  · rcases le_total a.val y.val with h|h
    · have := path_step F adj a y h hy
      omega
    · have := path_step F adj y a h (by omega)
      omega
  by_cases h2 : y.val = d+2
  · let b : Fin n := ⟨d+1, by omega⟩
    have hb : b.val = d+1 := rfl
    have ab : (S n d).Adj a b := ⟨by omega, Or.inl (Or.inr (Or.inl ⟨ha,hb⟩))⟩
    have by' : (S n d).Adj b y := by
      exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩
    have := adj a b ab
    have := adj b y by'
    omega
  have e : (S n d).Adj a y := by
    refine ⟨by omega, Or.inl (Or.inr ?_)⟩
    by_cases h : y.val = d+1
    · exact Or.inl ⟨ha,h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨ha,by omega⟩))
  have := adj a y e
  omega

theorem neighbor_cases (hd : 25 ≤ d) {x y : Fin n}
    (hne : x.val ≠ (d-3)/2) (h : (T n d).Adj x y) :
    y.val = x.val-1 ∨ y.val = x.val+1 ∨
    y.val = (if x.val ≤ d then d+2 else if x.val = d+2 then (d-3)/2+3 else (d-3)/2) := by
  simp only [T, model, fromRel] at h
  split_ifs <;> omega

private theorem four_into_three (u v w i j k l : ℕ)
    (hi : i = u ∨ i = v ∨ i = w) (hj : j = u ∨ j = v ∨ j = w)
    (hk : k = u ∨ k = v ∨ k = w) (hl : l = u ∨ l = v ∨ l = w) :
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with h|h|h <;>
    rcases hk with h'|h'|h' <;> rcases hl with h''|h''|h'' <;> first | left; omega | omega

theorem hub_fixed (hd : 25 ≤ d) (hn : n = d+5) (f : S n d ≃g T n d)
    (a : Fin n) (ha : a.val = (d-1)/2) : (f a).val = (d-3)/2 := by
  let i : Fin n := ⟨a.val+1, by omega⟩
  let j : Fin n := ⟨d+1, by omega⟩
  let k : Fin n := ⟨d+3, by omega⟩
  let l : Fin n := ⟨d+4, by omega⟩
  have hi : i.val = a.val+1 := rfl
  have hj : j.val = d+1 := rfl
  have hk : k.val = d+3 := rfl
  have hl : l.val = d+4 := rfl
  have ei : (S n d).Adj a i := ⟨by omega, Or.inl (Or.inl ⟨hi.symm,by omega⟩)⟩
  have ej : (S n d).Adj a j := ⟨by omega, Or.inl (Or.inr (Or.inl ⟨ha,hj⟩))⟩
  have ek : (S n d).Adj a k := ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,by omega⟩))))⟩
  have el : (S n d).Adj a l := ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,by omega⟩))))⟩
  by_contra hn'
  have H := fun {z : Fin n} (e : (S n d).Adj a z) =>
    neighbor_cases hd hn' (f.map_adj_iff.mpr e)
  have inj : ∀ x y, (f x).val = (f y).val → x = y :=
    fun _ _ h => f.toEquiv.injective (Fin.ext h)
  rcases four_into_three _ _ _ _ _ _ _ (H ei) (H ej) (H ek) (H el) with h|h|h|h|h|h <;>
    have := inj _ _ h <;> omega

theorem tie_distinct (hd : 25 ≤ d) (hn : n = d+5) (ho : d % 2 = 1) :
    ¬ Nonempty (S n d ≃g T n d) := by
  rintro ⟨f⟩
  let a : Fin n := ⟨(d-1)/2,by omega⟩
  have ha : a.val = (d-1)/2 := rfl
  let b : Fin n := ⟨d,by omega⟩
  have hb : b.val = d := rfl
  obtain ⟨y,hy⟩ := f.toEquiv.surjective b
  change f y = b at hy
  have hf := hub_fixed hd hn f a ha
  have h := from_hub hd hn (fun x => level d ((d-3)/2) (f x))
    (fun _ _ e => level_edge (by omega) (f.map_adj_iff.mpr e)) a ha y
  simp only [level, hy, hb, hf, if_pos (show (d-3)/2 ≤ d by omega), if_pos (le_refl d)] at h
  omega
end Diameter102.Graph
