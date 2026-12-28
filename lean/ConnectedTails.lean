import ConnectedIntervals

namespace Diameter102.Cycle

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {a : V} {n : ℕ}

def link (G : SimpleGraph V) (a : V) (n : ℕ) : V ⊕ Fin n → V ⊕ Fin n → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr j => x = a ∧ j.val = 0
  | .inr i, .inl y => y = a ∧ i.val = 0
  | .inr i, .inr j => i.val+1 = j.val ∨ j.val+1 = i.val

def addTail (G : SimpleGraph V) (a : V) (n : ℕ) : SimpleGraph (V ⊕ Fin n) where
  Adj := link G a n
  symm := by
    constructor
    rintro (x | i) (y | j) e
    · exact G.symm.symm _ _ e
    · exact e
    · exact e
    · exact Or.symm e
  loopless := by
    constructor
    rintro (x | i) e
    · exact G.loopless.irrefl x e
    · simp [link] at e

def connSets (G : SimpleGraph V) := {s : Set V | (G.induce s).Connected}

variable {t : Set (Fin n)} {s : Set V}

abbrev pairSet (s : Set V) (t : Set (Fin n)) := Set.sumEquiv.symm (s,t)

@[simp] theorem left_mem {x : V} : Sum.inl x ∈ pairSet s t ↔ x ∈ s := by
  simp [pairSet]

@[simp] theorem right_mem {i : Fin n} : Sum.inr i ∈ pairSet s t ↔ i ∈ t := by
  simp [pairSet]

theorem tail_step {P : V ⊕ Fin n → Prop} (h : Stable (addTail G a n) (pairSet s t) P) :
    Step t (fun i => P (.inr i)) :=
  fun _ hi _ hj hij => h _ (right_mem.mpr hi) _ (right_mem.mpr hj) (Or.inl hij)

theorem tail_cut (k : Fin n) (hk : k ∉ t) : Stable (addTail G a n) (pairSet s t)
    (Sum.elim (fun _ => False) (fun i => k.val < i.val)) := by
  rintro (x | i) hx (y | j) hy e
  · exact Iff.rfl
  · change False ↔ k.val < j.val
    have : j.val = 0 := e.2
    simp [this]
  · change k.val < i.val ↔ False
    have : i.val = 0 := e.2
    simp [this]
  · change k.val < i.val ↔ k.val < j.val
    have hi : i ≠ k := ne_of_mem_of_not_mem (right_mem.mp hx) hk
    have hj : j ≠ k := ne_of_mem_of_not_mem (right_mem.mp hy) hk
    change i.val+1 = j.val ∨ j.val+1 = i.val at e
    omega

theorem tail_band (h : ((addTail G a n).induce (pairSet s t)).Connected) : Band t := by
  intro i hi j hj k hik hkj
  by_contra hk
  have h' : k.val < i.val ↔ k.val < j.val := (conn_crit.mp h).2 _ (tail_cut k hk)
    _ (right_mem.mpr hi) _ (right_mem.mpr hj)
  have : j ≠ k := ne_of_mem_of_not_mem hj hk
  omega

theorem base_conn (h : ((addTail G a n).induce (pairSet s t)).Connected)
    (hs : s.Nonempty) : (G.induce s).Connected := by
  refine conn_crit.mpr ⟨hs,?_⟩
  intro P hp x hx y hy
  refine (conn_crit.mp h).2 (Sum.elim P (fun _ => P a)) ?_ _ (left_mem.mpr hx) _ (left_mem.mpr hy)
  rintro (u | i) hu (v | j) hv e
  · exact hp _ (left_mem.mp hu) _ (left_mem.mp hv) e
  · exact iff_of_eq (congrArg P e.1)
  · exact iff_of_eq (congrArg P e.1.symm)
  · exact Iff.rfl

theorem tail_contact (h : ((addTail G a n).induce (pairSet s t)).Connected)
    (hs : s.Nonempty) (ht : t.Nonempty) : a ∈ s := by
  by_contra ha
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi⟩ := ht
  have hp : Stable (addTail G a n) (pairSet s t) (Sum.elim (fun _ => False) (fun _ => True)) := by
    rintro (u | j) hu (v | k) hv e
    · exact Iff.rfl
    · exact (ha (e.1 ▸ left_mem.mp hu)).elim
    · exact (ha (e.1 ▸ left_mem.mp hv)).elim
    · exact Iff.rfl
  exact ((conn_crit.mp h).2 _ hp _ (left_mem.mpr hx) _ (right_mem.mpr hi)).mpr trivial

theorem tail_initial (h : ((addTail G a n).induce (pairSet s t)).Connected)
    (hs : s.Nonempty) (ht : t.Nonempty) : t ∈ Set.range initial := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,j,hij,hiff⟩ := band_endpoints ht (tail_band h)
  have hj := (hiff j).mpr ⟨hij,le_rfl⟩
  refine ⟨j, Set.ext fun k => ⟨fun hk => ?_,fun hk => ((hiff k).mp hk).2⟩⟩
  by_contra hk'
  have hd : False ↔ k.val < j.val := (conn_crit.mp h).2 _ (tail_cut k hk')
    _ (left_mem.mpr hx) _ (right_mem.mpr hj)
  exact hd.mpr (Fin.lt_def.mp (lt_of_le_of_ne hk (Ne.symm (ne_of_mem_of_not_mem hj hk'))))

theorem pair_to_extension (h : ((addTail G a n).induce (pairSet s t)).Connected) :
    (s,t) ∈ glued (connSets G) a n ∪ {∅} ×ˢ Set.range run := by
  by_cases hs : s.Nonempty
  · have hc := base_conn h hs
    by_cases ht : t.Nonempty
    · exact Or.inl (Or.inr ⟨⟨hc,tail_contact h hs ht⟩,tail_initial h hs ht⟩)
    · exact Or.inl (Or.inl ⟨hc,Set.not_nonempty_iff_eq_empty.mp ht⟩)
  · have ht : t.Nonempty := by
      obtain ⟨x | i,hx⟩ := (conn_crit.mp h).1
      · exact (hs ⟨x,left_mem.mp hx⟩).elim
      · exact ⟨i,right_mem.mp hx⟩
    exact Or.inr ⟨Set.not_nonempty_iff_eq_empty.mp hs,band_run ht (tail_band h)⟩

theorem run_connected (G : SimpleGraph V) (a : V) (p : Gap (n+1)) :
    ((addTail G a n).induce (pairSet ∅ (run p))).Connected := by
  refine conn_crit.mpr ⟨⟨_,right_mem.mpr (run_mem p)⟩,?_⟩
  intro P hP
  have hb : Band (run p) := fun _ hi _ hj _ hik hkj =>
    ⟨hi.1.trans hik,lt_of_le_of_lt hkj hj.2⟩
  rintro (x | i) hx (y | j) hy
  · exact (Set.notMem_empty x (left_mem.mp hx)).elim
  · exact (Set.notMem_empty x (left_mem.mp hx)).elim
  · exact (Set.notMem_empty y (left_mem.mp hy)).elim
  · exact steps_band (tail_step hP) hb _ (right_mem.mp hx) _ (right_mem.mp hy)

theorem glued_connected (h : (s,t) ∈ glued (connSets G) a n) :
    ((addTail G a n).induce (pairSet s t)).Connected := by
  have hs : (G.induce s).Connected := h.elim (fun h => h.1) (fun h => h.1.1)
  obtain ⟨x,hx⟩ := (conn_crit.mp hs).1
  refine conn_crit.mpr ⟨⟨_,left_mem.mpr hx⟩,?_⟩
  intro P hP
  have hc (y : V) (hy : y ∈ s) : P (.inl x) ↔ P (.inl y) :=
    (conn_crit.mp hs).2 (fun z => P (.inl z))
      (fun _ hu _ hv e => hP _ (left_mem.mpr hu) _ (left_mem.mpr hv) e) x hx y hy
  have hf (u : V ⊕ Fin n) (hu : u ∈ pairSet s t) : P (.inl x) ↔ P u := by
    cases u with
    | inl y => exact hc y (left_mem.mp hu)
    | inr i =>
      have hi := right_mem.mp hu
      rcases h with ⟨_,ht⟩ | ⟨⟨_,ha⟩,j,hj⟩
      · exact (Set.notMem_empty i ((show t = ∅ from ht) ▸ hi)).elim
      · have ht : initial j = t := hj
        subst t
        let z := first i
        have hz : z ∈ initial j := Nat.zero_le _
        have he : (addTail G a n).Adj (.inl a) (.inr z) := ⟨rfl,rfl⟩
        refine (hc _ ha).trans ((hP _ (left_mem.mpr ha) _ (right_mem.mpr hz) he).trans ?_)
        exact steps (tail_step hP) z i (Nat.zero_le _) (fun _ _ hki => le_trans hki
          (show i.val ≤ j.val from hi))
  exact fun u hu v hv => (hf u hu).symm.trans (hf v hv)

theorem addTail_connSets (G : SimpleGraph V) (a : V) (n : ℕ) :
    connSets (addTail G a n) = extension (connSets G) a n := by
  ext u
  constructor
  · intro h
    have he : pairSet (Set.sumEquiv u).1 (Set.sumEquiv u).2 = u := Set.sumEquiv.symm_apply_apply u
    exact ⟨_,pair_to_extension (show ((addTail G a n).induce
      (pairSet (Set.sumEquiv u).1 (Set.sumEquiv u).2)).Connected from he.symm ▸ h),he⟩
  · rintro ⟨⟨s,t⟩,(h | ⟨hs,p,hp⟩),rfl⟩
    · exact glued_connected h
    · have he : s = ∅ := hs
      have ht : run p = t := hp
      subst s t
      exact run_connected G a p

end Diameter102.Cycle
