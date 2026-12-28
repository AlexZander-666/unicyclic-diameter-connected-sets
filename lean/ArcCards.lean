import GraphCards
import Leaf

namespace Diameter102.Cycle

open SimpleGraph
variable {g : ℕ} {V : Type}

theorem H_eq (G : SimpleGraph V) (x : V) :
    H G x = ({s ∈ connSets G | x ∈ s}.ncard : ℤ) := by
  unfold H
  rw [← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr
    (⟨fun s => ⟨s.val.val, s.val.property,s.property⟩,
      fun t => ⟨⟨t.val,t.property.1⟩,t.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩ : Through G x ≃ {s ∈ connSets G | x ∈ s}))

def bitAt (p : Gap g) (x : Fin g) : Bool := decide (p.2.val < x.val ∧ x.val ≤ p.1.val)

theorem pick_mem (x y : Fin g) (p : Gap g) : y ∈ pick x p ↔ bitAt p y = bitAt p x := by
  simp only [pick, bitAt]
  split
  · rename_i h
    rw [decide_eq_true h]
    change (p.2.val < y.val ∧ y.val ≤ p.1.val) ↔ _
    exact decide_eq_true_iff.symm
  · rename_i h
    rw [decide_eq_false h]
    change ¬(p.2.val < y.val ∧ y.val ≤ p.1.val) ↔ _
    exact decide_eq_false_iff_not.symm

def marked (x y z : Fin g) :=
  ((Finset.univ : Finset (Gap g)).filter fun p =>
    bitAt p y = bitAt p x ∧ bitAt p z = bitAt p x).card + 1

theorem marked_card (x y z : Fin g) :
    {s ∈ rooted x | y ∈ s ∧ z ∈ s}.ncard = marked x y z := by
  let F := (Finset.univ : Finset (Gap g)).filter fun p =>
    bitAt p y = bitAt p x ∧ bitAt p z = bitAt p x
  have h : {s ∈ rooted x | y ∈ s ∧ z ∈ s} = insert Set.univ (pick x '' (F : Set (Gap g))) := by
    rw [rooted_eq]
    ext s
    constructor
    · rintro ⟨(rfl | ⟨p,rfl⟩),hy,hz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pick_mem _ _ _).mp hy,
          (pick_mem _ _ _).mp hz⟩,rfl⟩
    · rintro (rfl | ⟨p,hp,rfl⟩)
      · exact ⟨Or.inl rfl,Set.mem_univ _,Set.mem_univ _⟩
      · obtain ⟨_,hy,hz⟩ := Finset.mem_filter.mp (show p ∈ F from hp)
        exact ⟨Or.inr ⟨p,rfl⟩,(pick_mem _ _ _).mpr hy,(pick_mem _ _ _).mpr hz⟩
  rw [h, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ (pick_inj x), Set.ncard_coe_finset]
  · rfl
  · rintro ⟨p,_,hp⟩
    unfold pick at hp
    split at hp
    · exact segment_ne_univ p hp
    · exact compl_ne_univ p hp

theorem marked_pair (x y : Fin g) :
    (rooted y ∩ rooted x).ncard = marked x y y := by
  rw [← marked_card]
  congr 1
  ext s
  simp only [rooted, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

theorem extension_pair [Finite V] (C : Set (Set V)) (a b c : V) (n : ℕ) :
    ({t ∈ extension C a n | Sum.inl b ∈ t} ∩
     {t ∈ extension C a n | Sum.inl c ∈ t}).ncard =
    ({t ∈ C | b ∈ t} ∩ {t ∈ C | c ∈ t}).ncard +
    {t ∈ {u ∈ C | c ∈ u} | a ∈ t ∧ b ∈ t}.ncard * n := by
  let D := {t ∈ C | b ∈ t} ∩ {t ∈ C | c ∈ t}
  have h : {t ∈ extension C a n | Sum.inl b ∈ t} ∩
     {t ∈ extension C a n | Sum.inl c ∈ t} = Set.sumEquiv.symm '' glued D a n := by
    rw [extension_root, extension_root, ← Set.image_inter Set.sumEquiv.symm.injective]
    congr 1
    ext ⟨s,t⟩
    simp only [glued, D, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
    tauto
  have hd : {t ∈ D | a ∈ t} = {t ∈ {u ∈ C | c ∈ u} | a ∈ t ∧ b ∈ t} := by
    ext s
    simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [h, Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective, glued_card, hd]

theorem kernel_marked (x u : Fin g) (L R : ℕ) :
    H (kernel x L R) (.inl (.inl u)) =
      ↑(g.choose 2) + 1 + (marked u (first x) (first x) : ℤ) * L +
      ((marked u x x : ℤ) + (marked u (first x) x : ℤ) * L) * R := by
  rw [H_eq, kernel_sets, family, extension_root_card, extension_pair, extension_root_card]
  change ((↑((rooted u).ncard + (rooted (first x) ∩ rooted u).ncard * L +
    ((rooted x ∩ rooted u).ncard + {t ∈ rooted u | first x ∈ t ∧ x ∈ t}.ncard * L) * R) : ℤ)) = _
  rw [rooted_card, marked_pair, marked_pair, marked_card]
  push_cast
  rfl

def opposite (q : ℕ) (hq : 0 < q) : Fin (q+q) := ⟨q,by omega⟩

def arcPos {q : ℕ} (u : Fin (q+q)) := min u.val (q+q-u.val)

def ExactMarks (q : ℕ) (x u : Fin (q+q)) (z : ℕ) :=
  2 * (marked u (first x) (first x) : ℤ) = A2 q q - 2*z*(2*q-z) ∧
  2 * (marked u x x : ℤ) = B2 q q + 2*z^2 ∧
  2 * (marked u (first x) x : ℤ) = B2 q q - 2*z*(q-z)

set_option maxHeartbeats 1000000 in
theorem exactMarks_two : ∀ u : Fin (2+2),
    ExactMarks 2 (opposite 2 (by decide)) u (arcPos u) := by
  unfold ExactMarks
  decide

set_option maxHeartbeats 2000000 in
theorem exactMarks_three : ∀ u : Fin (3+3),
    ExactMarks 3 (opposite 3 (by decide)) u (arcPos u) := by
  unfold ExactMarks
  decide

theorem kernel_arc (q : ℕ) (hq : q = 2 ∨ q = 3) (u : Fin (q+q)) (L R : ℕ) :
    8 * H (kernel (opposite q (by omega)) L R) (.inl (.inl u)) =
      arcRoot (↑L + q + R) q L (arcPos u) := by
  have he : ExactMarks q (opposite q (by omega)) u (arcPos u) := by
    rcases hq with rfl | rfl
    · exact exactMarks_two u
    · exact exactMarks_three u
  obtain ⟨h1,h2,h3⟩ := he
  have ha := gap_twice (q+q)
  push_cast at ha
  rw [kernel_marked]
  unfold arcRoot A2 B2
  unfold A2 at h1
  unfold B2 at h2 h3
  linear_combination 4 * ha + 4 * (L : ℤ) * h1 + 4 * (R : ℤ) * h2 + 4 * (L : ℤ) * R * h3

theorem arc_flip (q z L R : ℤ) :
    arcRoot (L+q+R) q L z = arcRoot (L+q+R) q R (q-z) := by
  unfold arcRoot A2 B2
  ring

theorem kernel_noncontact (q : ℕ) (hq : q = 2 ∨ q = 3) (u : Fin (q+q))
    (hu : u.val ≠ 0) (hu' : u.val ≠ q) (L R : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z < q ∧
      8 * H (kernel (opposite q (by omega)) L R) (.inl (.inl u)) =
      arcRoot (↑L + q + R) q (max L R : ℕ) z := by
  have hz : 0 < arcPos u ∧ arcPos u < q := by unfold arcPos; omega
  rw [kernel_arc q hq]
  rcases le_total R L with h | h
  · rw [max_eq_left h]
    exact ⟨_,by omega,by omega,rfl⟩
  · rw [max_eq_right h]
    exact ⟨q - (arcPos u : ℤ),by omega,by omega,arc_flip ..⟩

theorem kernel_rootAt_cycle (q : ℕ) (hq : q = 2 ∨ q = 3) (u : Fin (q+q)) (L R : ℕ) :
    ∃ X : ℕ, (X = L ∨ X = R) ∧ RootAt (↑L+q+R) q X
      (8 * H (kernel (opposite q (by omega)) L R) (.inl (.inl u))) := by
  by_cases h0 : u.val = 0
  · refine ⟨L,Or.inl rfl,Or.inl ?_⟩
    rw [kernel_arc q hq, show arcPos u = 0 by unfold arcPos; omega]
    unfold arcRoot hub
    ring
  by_cases hx : u.val = q
  · refine ⟨R,Or.inr rfl,Or.inl ?_⟩
    rw [kernel_arc q hq, show arcPos u = q by unfold arcPos; omega,arc_flip]
    unfold arcRoot hub
    ring
  obtain ⟨z,hz,hzq,he⟩ := kernel_noncontact q hq u h0 hx L R
  exact ⟨max L R,by omega,Or.inr (Or.inl ⟨z,hz,hzq,by omega,by omega,he⟩)⟩

end Diameter102.Cycle
