import CountBridge
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic

namespace Diameter102.Cycle

/-- A pair of cuts encoding a nonempty interval (lo,hi]. -/
abbrev Gap (n : ℕ) := Σ hi : Fin n, Fin hi.val

theorem gap_card (n : ℕ) : Nat.card (Gap n) = n.choose 2 := by
  simp only [Gap, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

theorem gap_twice (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * (n - 1 : ℤ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add,
      Nat.cast_succ]
    linarith

variable {n g j : ℕ}

theorem gap_ext {p q : Gap n} (hh : p.1.val = q.1.val) (hl : p.2.val = q.2.val) :
    p = q := Sigma.ext (Fin.ext hh) ((Fin.heq_ext_iff hh).mpr hl)

def segment (p : Gap g) : Set (Fin g) := {v | p.2.val < v.val ∧ v.val ≤ p.1.val}

theorem segment_inj : Function.Injective (@segment g) := by
  intro p q h
  have hp := Set.ext_iff.mp h p.1
  have hq := Set.ext_iff.mp h q.1
  have hp' := Set.ext_iff.mp h ⟨p.2.val+1, by omega⟩
  have hq' := Set.ext_iff.mp h ⟨q.2.val+1, by omega⟩
  simp only [segment, Set.mem_ofPred_eq] at *
  exact gap_ext (by omega) (by omega)

theorem hi_mem (p : Gap g) : p.1 ∈ segment p := ⟨p.2.isLt, le_rfl⟩

theorem zero_not_mem (p : Gap g) (h : 0 < g) : (⟨0,h⟩ : Fin g) ∉ segment p :=
  fun h' => Nat.not_lt_zero _ h'.1

theorem segment_ne_compl (p q : Gap g) : segment p ≠ (segment q)ᶜ :=
  fun h => zero_not_mem p (p.1.pos) (h.symm ▸ (show (⟨0, p.1.pos⟩ : Fin g) ∈ (segment q)ᶜ
    from zero_not_mem q p.1.pos))

theorem segment_nonempty (p : Gap g) : (segment p).Nonempty := ⟨_, hi_mem p⟩

theorem segment_ne_univ (p : Gap g) : segment p ≠ Set.univ :=
  fun h => zero_not_mem p (p.1.pos) (h.symm ▸ Set.mem_univ _)

theorem compl_ne_univ (p : Gap g) : (segment p)ᶜ ≠ Set.univ :=
  fun h => (show p.1 ∈ (segment p)ᶜ from h.symm ▸ Set.mem_univ _) (hi_mem p)

/-- Consecutive sets around a cut at vertex zero, including the whole cycle. -/
def arcs (g : ℕ) : Set (Set (Fin g)) :=
  insert Set.univ (Set.range segment ∪ Set.range (fun p : Gap g => (segment p)ᶜ))

theorem arcs_card (g : ℕ) : (arcs g).ncard = g.choose 2 + g.choose 2 + 1 := by
  have disj : Disjoint (Set.range (@segment g)) (Set.range (fun p : Gap g => (segment p)ᶜ)) :=
    Set.disjoint_left.mpr <| by
      rintro _ ⟨p,rfl⟩ ⟨q,h⟩
      exact segment_ne_compl p q h.symm
  unfold arcs
  rw [Set.ncard_insert_of_notMem, Set.ncard_union_eq disj, Set.ncard_range_of_injective segment_inj,
    Set.ncard_range_of_injective (f := fun p : Gap g => (segment p)ᶜ) (compl_injective.comp segment_inj), gap_card]
  rintro (⟨p,h⟩ | ⟨p,h⟩)
  · exact segment_ne_univ p h
  · exact compl_ne_univ p h

def rooted (x : Fin g) := {s ∈ arcs g | x ∈ s}

def pick (x : Fin g) (p : Gap g) : Set (Fin g) :=
  if p.2.val < x.val ∧ x.val ≤ p.1.val then segment p else (segment p)ᶜ

theorem pick_inj (x : Fin g) : Function.Injective (pick x) := by
  intro p q
  unfold pick
  split_ifs
  · exact fun h => segment_inj h
  · exact fun h => (segment_ne_compl p q h).elim
  · exact fun h => (segment_ne_compl q p h.symm).elim
  · exact fun h => segment_inj (compl_injective h)

theorem rooted_eq (x : Fin g) : rooted x = insert Set.univ (Set.range (pick x)) := by
  ext s
  constructor
  · rintro ⟨(rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩),hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, if_pos hx⟩
    · exact Or.inr ⟨p, if_neg hx⟩
  · rintro (rfl | ⟨p,rfl⟩)
    · exact ⟨Or.inl rfl, Set.mem_univ _⟩
    · unfold pick
      split
      · exact ⟨Or.inr (Or.inl ⟨p,rfl⟩), by assumption⟩
      · exact ⟨Or.inr (Or.inr ⟨p,rfl⟩), by assumption⟩

theorem rooted_card (x : Fin g) : (rooted x).ncard = g.choose 2 + 1 := by
  rw [rooted_eq, Set.ncard_insert_of_notMem, Set.ncard_range_of_injective (pick_inj x), gap_card]
  rintro ⟨p,h⟩
  unfold pick at h
  split at h
  · exact segment_ne_univ p h
  · exact compl_ne_univ p h

def first (x : Fin g) : Fin g := ⟨0,x.pos⟩

def cross (x : Fin g) (p : Fin x.val × Fin (g-x.val)) : Gap g :=
  ⟨⟨x.val+p.2.val, by omega⟩, ⟨p.1.val, by simp; omega⟩⟩

theorem cross_inj (x : Fin g) : Function.Injective (cross x) := by
  intro p q h
  have hi := congrArg (fun t : Gap g => t.1.val) h
  have lo := congrArg (fun t : Gap g => t.2.val) h
  simp only [cross] at hi lo
  exact Prod.ext (Fin.ext lo) (Fin.ext (by omega))

theorem cross_iff (x : Fin g) (p : Gap g) : x ∈ segment p ↔ p ∈ Set.range (cross x) := by
  constructor
  · rintro ⟨hl,hh⟩
    refine ⟨(⟨p.2.val,hl⟩, ⟨p.1.val-x.val,by omega⟩),gap_ext ?_ rfl⟩
    exact Nat.add_sub_of_le hh
  · rintro ⟨q,rfl⟩
    exact ⟨q.1.isLt,Nat.le_add_right ..⟩

theorem rooted_sdiff (x : Fin g) :
    rooted x \ rooted (first x) = Set.range (segment ∘ cross x) := by
  ext s
  constructor
  · rintro ⟨⟨hs,hx⟩,hz⟩
    have hn : first x ∉ s := fun h => hz ⟨hs,h⟩
    rcases hs with rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact (hn (Set.mem_univ _)).elim
    · obtain ⟨q,rfl⟩ := (cross_iff x p).mp hx
      exact ⟨q,rfl⟩
    · exact (hn (zero_not_mem p x.pos)).elim
  · rintro ⟨q,rfl⟩
    exact ⟨⟨Or.inr (Or.inl ⟨cross x q,rfl⟩), (cross_iff x _).mpr ⟨q,rfl⟩⟩,
      fun h => zero_not_mem _ x.pos h.2⟩

theorem both_card (x : Fin g) : 2 * ((rooted (first x) ∩ rooted x).ncard : ℤ) =
    B2 (↑g - x.val) x.val := by
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (rooted x) (rooted (first x))
  rw [Set.inter_comm, rooted_sdiff, Set.ncard_range_of_injective
    (segment_inj.comp (cross_inj x)), Nat.card_prod, Nat.card_fin, Nat.card_fin, rooted_card] at h
  have h' := congrArg (fun a : ℕ => (a : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub x.isLt.le] at h'
  unfold B2
  linarith only [gap_twice g, h']

theorem one_card (x : Fin g) : 2 * ((rooted x).ncard : ℤ) = A2 (↑g - x.val) x.val := by
  rw [rooted_card]
  unfold A2
  push_cast
  linarith only [gap_twice g]

theorem all_card (g : ℕ) : ((arcs g).ncard : ℤ) = (g:ℤ)^2 - g + 1 := by
  rw [arcs_card]
  push_cast
  linarith only [gap_twice g]

end Diameter102.Cycle
