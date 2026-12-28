import CycleIntervals
import Mathlib.Tactic.LinearCombination

namespace Diameter102.Cycle

variable {n g : ℕ} {V : Type}

def run (p : Gap (n+1)) : Set (Fin n) := {i | p.2.val ≤ i.val ∧ i.val < p.1.val}

theorem run_mem (p : Gap (n+1)) : (⟨p.2.val, by omega⟩ : Fin n) ∈ run p :=
  ⟨le_rfl, p.2.isLt⟩

theorem run_inj : Function.Injective (@run n) := by
  intro p q h
  have hp := Set.ext_iff.mp h ⟨p.2.val, by omega⟩
  have hq := Set.ext_iff.mp h ⟨q.2.val, by omega⟩
  have hp' := Set.ext_iff.mp h ⟨p.1.val-1, by have := p.2.isLt; omega⟩
  have hq' := Set.ext_iff.mp h ⟨q.1.val-1, by have := q.2.isLt; omega⟩
  simp only [run, Set.mem_ofPred_eq] at *
  exact gap_ext (by omega) (by omega)

def initial (j : Fin n) : Set (Fin n) := {i | i ≤ j}

theorem initial_inj : Function.Injective (@initial n) := by
  intro p q h
  exact le_antisymm ((Set.ext_iff.mp h p).mp (le_refl p)) ((Set.ext_iff.mp h q).mpr (le_refl q))

def glued (C : Set (Set V)) (a : V) (n : ℕ) : Set (Set V × Set (Fin n)) :=
  C ×ˢ {∅} ∪ {t ∈ C | a ∈ t} ×ˢ Set.range initial

theorem glued_card [Finite V] (C : Set (Set V)) (a : V) (n : ℕ) :
    (glued C a n).ncard = C.ncard + {t ∈ C | a ∈ t}.ncard * n := by
  unfold glued
  rw [Set.ncard_union_eq, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton,
    Set.ncard_range_of_injective initial_inj, Nat.card_fin, mul_one]
  apply Set.disjoint_left.mpr
  rintro ⟨s,t⟩ ⟨_,ht⟩ ⟨_,j,hj⟩
  have h : initial j = ∅ := hj.trans ht
  exact Set.notMem_empty j (h ▸ (show j ∈ initial j from le_refl j))

def extension (C : Set (Set V)) (a : V) (n : ℕ) : Set (Set (V ⊕ Fin n)) :=
  Set.sumEquiv.symm '' (glued C a n ∪ {∅} ×ˢ Set.range run)

theorem extension_card [Finite V] (C : Set (Set V)) (a : V) (n : ℕ) :
    (extension C a n).ncard = C.ncard + {t ∈ C | a ∈ t}.ncard * n + (n+1).choose 2 := by
  unfold extension
  rw [Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective, Set.ncard_union_eq,
    glued_card, Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_range_of_injective run_inj,
    gap_card]
  apply Set.disjoint_left.mpr
  rintro ⟨s,t⟩ (⟨_,ht⟩ | ⟨⟨_,ha⟩,_⟩) ⟨hs,p,hp⟩
  · have h : run p = ∅ := hp.trans ht
    exact Set.notMem_empty _ (h ▸ run_mem p)
  · have h : s = ∅ := hs
    exact Set.notMem_empty a (h ▸ ha)

theorem extension_root (C : Set (Set V)) (a b : V) (n : ℕ) :
    {t ∈ extension C a n | Sum.inl b ∈ t} =
    Set.sumEquiv.symm '' glued {t ∈ C | b ∈ t} a n := by
  ext s
  constructor
  · rintro ⟨⟨⟨t,u⟩,h,rfl⟩,hb⟩
    simp at hb
    refine ⟨⟨t,u⟩,?_,rfl⟩
    rcases h with (⟨ht,hu⟩ | ⟨⟨ht,ha⟩,hu⟩) | ⟨ht,_⟩
    · exact Or.inl ⟨⟨ht,hb⟩,hu⟩
    · exact Or.inr ⟨⟨⟨ht,hb⟩,ha⟩,hu⟩
    · exact (Set.notMem_empty b ((show t = ∅ from ht) ▸ hb)).elim
  · rintro ⟨⟨t,u⟩,h,rfl⟩
    rcases h with ⟨⟨ht,hb⟩,hu⟩ | ⟨⟨⟨ht,hb⟩,ha⟩,hu⟩
    · exact ⟨⟨⟨t,u⟩,Or.inl (Or.inl ⟨ht,hu⟩),rfl⟩,by simpa using hb⟩
    · exact ⟨⟨⟨t,u⟩,Or.inl (Or.inr ⟨⟨ht,ha⟩,hu⟩),rfl⟩,by simpa using hb⟩

theorem extension_root_card [Finite V] (C : Set (Set V)) (a b : V) (n : ℕ) :
    {t ∈ extension C a n | Sum.inl b ∈ t}.ncard =
    {t ∈ C | b ∈ t}.ncard + ({t ∈ C | a ∈ t} ∩ {t ∈ C | b ∈ t}).ncard * n := by
  rw [extension_root, Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective, glued_card]
  have h : {t ∈ {t ∈ C | b ∈ t} | a ∈ t} = {t ∈ C | a ∈ t} ∩ {t ∈ C | b ∈ t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [h]

def family (x : Fin g) (L R : ℕ) :=
  extension (extension (arcs g) (first x) L) (.inl x) R

theorem family_card (x : Fin g) (L R : ℕ) :
    (family x L R).ncard = (arcs g).ncard + (rooted (first x)).ncard * L +
      (L+1).choose 2 + ((rooted x).ncard + (rooted (first x) ∩ rooted x).ncard * L) * R +
      (R+1).choose 2 := by
  unfold family
  rw [extension_card, extension_card, extension_root_card]
  rfl

theorem family_core (x : Fin g) (L R : ℕ) :
    8 * ((family x L R).ncard : ℤ) =
      core (↑L + x.val + R) (↑g - x.val) x.val L := by
  rw [family_card]
  push_cast
  have hL := gap_twice (L+1)
  have hR := gap_twice (R+1)
  push_cast at hL hR
  rw [all_card, rooted_card (first x), rooted_card x]
  have hb := both_card x
  unfold B2 at hb
  unfold core A2 B2
  push_cast
  linear_combination 4 * hL + 4 * hR + 4 * (L + R : ℤ) * gap_twice g +
    4 * (L : ℤ) * R * hb

theorem family_core_arcs (j l L R : ℕ) (hl : 0 < l) :
    8 * ((family (⟨j, by omega⟩ : Fin (j+l)) L R).ncard : ℤ) =
      core (↑L + j + R) l j L := by
  rw [family_core]
  simp

theorem extension_both [Finite V] (C : Set (Set V)) (a b : V) (n : ℕ) :
    ({t ∈ extension C a n | Sum.inl b ∈ t} ∩
     {t ∈ extension C a n | Sum.inl a ∈ t}).ncard =
    ({t ∈ C | a ∈ t} ∩ {t ∈ C | b ∈ t}).ncard * (n+1) := by
  let D := {t ∈ C | a ∈ t} ∩ {t ∈ C | b ∈ t}
  have h : {t ∈ extension C a n | Sum.inl b ∈ t} ∩
     {t ∈ extension C a n | Sum.inl a ∈ t} = Set.sumEquiv.symm '' glued D a n := by
    rw [extension_root, extension_root, ← Set.image_inter Set.sumEquiv.symm.injective]
    congr 1
    ext ⟨s,t⟩
    simp only [glued, D, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
    tauto
  have hd : {t ∈ D | a ∈ t} = D := Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,h.1.2⟩⟩
  rw [h, Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective, glued_card, hd, mul_add,
    mul_one, add_comm]

theorem family_hub (x : Fin g) (L R : ℕ) :
    8 * ({t ∈ family x L R | Sum.inl (.inl (first x)) ∈ t}.ncard : ℤ) =
      hub (↑L + x.val + R) (↑g - x.val) x.val L := by
  unfold family
  rw [extension_root_card, extension_both, extension_root_card, Set.inter_self]
  change 8 * (((rooted (first x)).ncard + (rooted (first x)).ncard * L +
      (rooted (first x) ∩ rooted x).ncard * (L+1) * R : ℕ) : ℤ) = _
  rw [rooted_card]
  push_cast
  have hb := both_card x
  unfold B2 at hb
  unfold hub A2 B2
  linear_combination 4 * (L + 1 : ℤ) * gap_twice g + 4 * (L + 1 : ℤ) * R * hb

end Diameter102.Cycle
