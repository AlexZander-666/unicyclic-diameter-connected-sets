import ArcCards
import HangLegal

/-! # Connected induced sets rooted on the first tail

The index i of a new tail vertex starts at zero. Its distance from the
contact is p = i.val + 1.
-/

open SimpleGraph Sum

namespace Diameter102.Cycle

variable {V : Type} {n g : ℕ}

private def finish (i : Fin n) (j : Fin (n - i.val)) : Fin n :=
  ⟨i.val + j.val, by omega⟩

private def cuts (i : Fin n) (p : Fin (i.val+1) × Fin (n-i.val)) : Gap (n+1) :=
  ⟨⟨i.val + p.2.val + 1, by omega⟩, ⟨p.1.val, by simp; omega⟩⟩

private def heads (i : Fin n) := {t ∈ Set.range (@initial n) | i ∈ t}
private def spans (i : Fin n) := {t ∈ Set.range (@run n) | i ∈ t}

private theorem heads_card (i : Fin n) : (heads i).ncard = n - i.val := by
  have hi : Function.Injective (finish i) := by
    intro j k h
    have he := congrArg Fin.val h
    simp only [finish] at he
    exact Fin.ext (by omega)
  have he : heads i = Set.range (initial ∘ finish i) := by
    ext s
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      change i.val ≤ j.val at hj
      exact ⟨⟨j.val - i.val, by omega⟩, congrArg initial (Fin.ext (Nat.add_sub_of_le hj))⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨finish i j, rfl⟩, Nat.le_add_right _ _⟩
  rw [he, Set.ncard_range_of_injective (initial_inj.comp hi), Nat.card_fin]

private theorem spans_card (i : Fin n) : (spans i).ncard = (i.val+1) * (n-i.val) := by
  have hi : Function.Injective (cuts i) := by
    intro p q h
    have hh := congrArg (fun t : Gap (n+1) ↦ t.1.val) h
    have hl := congrArg (fun t : Gap (n+1) ↦ t.2.val) h
    simp only [cuts] at hh hl
    exact Prod.ext (Fin.ext hl) (Fin.ext (by omega))
  have he : spans i = Set.range (run ∘ cuts i) := by
    ext s
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      change p.2.val ≤ i.val ∧ i.val < p.1.val at hp
      refine ⟨(⟨p.2.val, by omega⟩, ⟨p.1.val - i.val - 1, by omega⟩),
        congrArg run (gap_ext ?_ rfl)⟩
      simp only [cuts]
      omega
    · rintro ⟨p, rfl⟩
      refine ⟨⟨cuts i p, rfl⟩, ?_⟩
      simp only [Function.comp_apply, run, cuts, Set.mem_ofPred_eq]
      omega
  rw [he, Set.ncard_range_of_injective (run_inj.comp hi), Nat.card_prod, Nat.card_fin,
    Nat.card_fin]

private theorem extension_tail (C : Set (Set V)) (a : V) (i : Fin n) :
    {s ∈ extension C a n | inr i ∈ s} =
      Set.sumEquiv.symm '' ({s ∈ C | a ∈ s} ×ˢ heads i ∪ {∅} ×ˢ spans i) := by
  ext s
  obtain ⟨⟨s,t⟩, rfl⟩ := Set.sumEquiv.symm.surjective s
  have mem (U : Set (Set V × Set (Fin n))) :
      Set.sumEquiv.symm (s,t) ∈ Set.sumEquiv.symm '' U ↔ (s,t) ∈ U :=
    ⟨fun ⟨_, hu, e⟩ ↦ Set.sumEquiv.symm.injective e ▸ hu, fun h ↦ ⟨_, h, rfl⟩⟩
  simp only [extension, Set.mem_ofPred_eq, mem]
  simp only [glued, heads, spans, Set.mem_prod, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, right_mem]
  have : t = ∅ → i ∉ t := fun e ↦ e.symm ▸ Set.notMem_empty _
  tauto

private theorem extension_tail_card [Finite V] (C : Set (Set V)) (a : V) (i : Fin n) :
    {s ∈ extension C a n | inr i ∈ s}.ncard =
      {s ∈ C | a ∈ s}.ncard * (n-i.val) + (i.val+1) * (n-i.val) := by
  rw [extension_tail, Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective,
    Set.ncard_union_eq, Set.ncard_prod, Set.ncard_prod, heads_card, spans_card,
    Set.ncard_singleton, one_mul]
  apply Set.disjoint_left.mpr
  rintro ⟨s,t⟩ ⟨⟨_,ha⟩,_⟩ ⟨hs,_⟩
  exact Set.notMem_empty a ((show s = ∅ from hs) ▸ ha)

private theorem extension_tail_pair [Finite V] (C : Set (Set V)) (a b : V) (i : Fin n) :
    ({s ∈ extension C a n | inl b ∈ s} ∩ {s ∈ extension C a n | inr i ∈ s}).ncard =
      ({s ∈ C | a ∈ s} ∩ {s ∈ C | b ∈ s}).ncard * (n-i.val) := by
  have h : {s ∈ extension C a n | inl b ∈ s} ∩ {s ∈ extension C a n | inr i ∈ s} =
      Set.sumEquiv.symm '' (({s ∈ C | a ∈ s} ∩ {s ∈ C | b ∈ s}) ×ˢ heads i) := by
    rw [extension_root, extension_tail, ← Set.image_inter Set.sumEquiv.symm.injective]
    congr 1
    ext ⟨s,t⟩
    simp only [glued, heads, Set.mem_prod, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Set.mem_inter_iff]
    have ht : t = ∅ → i ∉ t := fun e ↦ e.symm ▸ Set.notMem_empty _
    have hs : s = ∅ → a ∉ s := fun e ↦ e.symm ▸ Set.notMem_empty _
    have hb : s = ∅ → b ∉ s := fun e ↦ e.symm ▸ Set.notMem_empty _
    tauto
  rw [h, Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective,
    Set.ncard_prod, heads_card]

theorem kernel_tail_general (x : Fin g) (L R : ℕ) (i : Fin L) :
    8 * H (kernel x L R) (inl (inr i)) =
      4 * ((L : ℤ) - i.val) * (2 * (i.val + 1 : ℤ) + A2 (g - x.val : ℤ) x.val +
        B2 (g - x.val : ℤ) x.val * R) := by
  rw [H_eq, kernel_sets, family, extension_root_card, extension_tail_card,
    extension_tail_pair]
  change 8 * (((rooted (first x)).ncard * (L-i.val) + (i.val+1) * (L-i.val) +
    (rooted (first x) ∩ rooted x).ncard * (L-i.val) * R : ℕ) : ℤ) = _
  have ho : 2 * ((rooted (first x)).ncard : ℤ) = A2 (g - x.val : ℤ) x.val := by
    rw [rooted_card, ← rooted_card x]
    exact one_card x
  rw [← ho, ← both_card x]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub i.isLt.le]
  ring

theorem kernel_tail (q L R p : ℕ) (hq : 0 < q) (hp : 1 ≤ p) (hpL : p ≤ L) :
    8 * H (kernel (⟨q, by omega⟩ : Fin (q+q)) L R) (inl (inr ⟨p-1, by omega⟩)) =
      tailRoot (L + q + R : ℤ) q L p := by
  rw [kernel_tail_general, tailRoot]
  simp only [Nat.cast_sub hp, Nat.cast_one, Nat.cast_add, A2, B2]
  ring

/-- Position on the diametral path, folding the complementary arc back toward
zero. Each edge can increase this coordinate by at most one. -/
private def level (x : Fin g) (L R : ℕ) : (Fin g ⊕ Fin L) ⊕ Fin R → ℕ
  | inl (inl z) => L + min z.val (g - z.val)
  | inl (inr i) => L - (i.val+1)
  | inr j => L + x.val + j.val + 1

private theorem level_adj (x : Fin g) (L R : ℕ) (hx : x.val ≤ g - x.val)
    {u v} (h : (kernel x L R).Adj u v) : level x L R v ≤ level x L R u + 1 := by
  rcases u with ((u | i) | j) <;> rcases v with ((v | k) | m) <;>
    simp only [kernel, addTail, link, circle, fromRel_adj, first, level,
      Fin.ext_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h ⊢ <;> omega

private theorem level_dist (x : Fin g) (L R : ℕ) (hx : x.val ≤ g - x.val)
    (hc : (kernel x L R).Connected) (u v) :
    level x L R v ≤ level x L R u + (kernel x L R).dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h' := level_adj x L R hx h
    rw [Walk.length_cons]
    omega

private theorem right_max (x : Fin g) (L R : ℕ) (hx : x.val ≤ g - x.val) :
    ∃ v, level x L R v = L + x.val + R := by
  by_cases h : R = 0
  · exact ⟨inl (inl x), by simp [level, h, min_eq_left hx]⟩
  · exact ⟨inr ⟨R-1, by omega⟩, by simp only [level]; omega⟩

theorem tail_end_lower (x : Fin g) (L R : ℕ) (hx : x.val ≤ g - x.val)
    (hc : (kernel x L R).Connected) (hL : 0 < L) :
    ∃ v, L + x.val + R ≤ (kernel x L R).dist (inl (inr ⟨L-1, by omega⟩)) v := by
  obtain ⟨v, hv⟩ := right_max x L R hx
  have h := level_dist x L R hx hc (inl (inr ⟨L-1, by omega⟩)) v
  rw [hv] at h
  simp only [level] at h
  exact ⟨v, by omega⟩

open Diameter102.Graph

theorem no_leaf_of_far [Finite V] (G : SimpleGraph V) (x : V) (k d : ℕ) (hk : 0 < k)
    (hf : G.Connected → ∃ v, d ≤ G.dist x v) : ¬ Eligible (hang G x k) d := by
  intro he
  have hc := (connected_hang_iff G x k).mp he.1
  obtain ⟨v, hv⟩ := hf hc
  have hb := (root_bound_hang G x k hc hk v).trans_eq he.2.2
  exact Nat.not_succ_le_self _ (hb.trans hv)

/-- A new leaf at the outer endpoint forces distance at least d+1, even if
the second tail is empty. No diameter hypothesis on the bare kernel is needed. -/
theorem tail_end_not_eligible (x : Fin g) (L R k : ℕ) (hx : x.val ≤ g - x.val)
    (hL : 0 < L) (hk : 0 < k) :
    ¬ Eligible (hang (kernel x L R) (inl (inr ⟨L-1, by omega⟩)) k) (L + x.val + R) :=
  no_leaf_of_far (kernel x L R) (inl (inr ⟨L-1, by omega⟩)) k (L + x.val + R) hk
    (fun hc ↦ tail_end_lower x L R hx hc hL)

/-- The actual rooted kernel count is in the tail branch of RootAt. -/
theorem kernel_tail_rootAt (q L R k : ℕ) (hq : 0 < q) (hk : 0 < k) (i : Fin L)
    (he : Eligible (hang (kernel (⟨q, by omega⟩ : Fin (q+q)) L R) (inl (inr i)) k)
      (L + q + R)) :
    RootAt (L + q + R : ℤ) q L
      (8 * H (kernel (⟨q, by omega⟩ : Fin (q+q)) L R) (inl (inr i))) := by
  have hi : i.val + 1 < L := by
    by_contra h
    have hi : i = ⟨L-1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi] at he
    exact tail_end_not_eligible (⟨q, by omega⟩ : Fin (q+q)) L R k (by simp)
      (by omega) hk he
  refine Or.inr (Or.inr ⟨↑(i.val+1 : ℕ), by omega, by omega, ?_⟩)
  exact kernel_tail q L R (i.val+1) hq (by omega) (by omega)

end Diameter102.Cycle
