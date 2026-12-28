import Pull

namespace Diameter102.Pull

open SimpleGraph Sum Diameter102.Cycle

variable {V W : Type} (D : SimpleGraph V) (F E : SimpleGraph W) (p : V) (K : W → Prop)

def attach : SimpleGraph (V ⊕ W) where
  Adj
  | inl u, inl v => D.Adj u v
  | inl u, inr w => u = p ∧ K w
  | inr w, inl v => v = p ∧ K w
  | inr w, inr z => F.Adj w z
  symm := ⟨fun {a b} => by cases a <;> cases b; exacts [Adj.symm, id, id, Adj.symm]⟩
  loopless := ⟨fun a => by cases a; exacts [D.loopless.irrefl _, F.loopless.irrefl _]⟩

def supported := {t : Set W | ∀ Q, Stable F t Q →
    (∀ w ∈ t, K w → Q w) → ∀ w ∈ t, Q w}

def yes (D : SimpleGraph V) (p : V) := {s ∈ connSets D | p ∈ s}
def no (D : SimpleGraph V) (p : V) := {s ∈ connSets D | p ∉ s}

abbrev pair (s : Set V) (t : Set W) := Set.sumEquiv.symm (s,t)

variable {D F p K} {s : Set V} {t : Set W}

@[simp] theorem lmem {u : V} : inl u ∈ pair s t ↔ u ∈ s := by simp [pair]
@[simp] theorem rmem {w : W} : inr w ∈ pair s t ↔ w ∈ t := by simp [pair]

theorem left_conn (hc : ((attach D F p K).induce (pair s t)).Connected) (hs : s.Nonempty) :
    (D.induce s).Connected := by
  refine conn_crit.mpr ⟨hs,?_⟩
  intro P h u hu v hv
  refine (conn_crit.mp hc).2 (Sum.elim P (fun _ => P p)) ?_ _ (lmem.mpr hu) _ (lmem.mpr hv)
  rintro (a | a) ha (b | b) hb e
  · exact h _ (lmem.mp ha) _ (lmem.mp hb) e
  · exact iff_of_eq (congrArg P e.1)
  · exact iff_of_eq (congrArg P e.1.symm)
  · exact Iff.rfl

theorem right_only (hc : ((attach D F p K).induce (pair ∅ t)).Connected) :
    (F.induce t).Connected := by
  obtain ⟨hn,hh⟩ := conn_crit.mp hc
  refine conn_crit.mpr ⟨?_,?_⟩
  · obtain ⟨u | w,h⟩ := hn
    · exact (Set.notMem_empty _ (lmem.mp h)).elim
    · exact ⟨w,rmem.mp h⟩
  · intro P h u hu v hv
    refine hh (Sum.elim (fun _ => False) P) ?_ _ (rmem.mpr hu) _ (rmem.mpr hv)
    rintro (a | a) ha (b | b) hb e
    · exact Iff.rfl
    · exact (Set.notMem_empty _ (lmem.mp ha)).elim
    · exact (Set.notMem_empty _ (lmem.mp hb)).elim
    · exact h _ (rmem.mp ha) _ (rmem.mp hb) e

theorem left_avoid (hc : ((attach D F p K).induce (pair s t)).Connected)
    (hs : s.Nonempty) (hp : p ∉ s) : t = ∅ := by
  obtain ⟨u,hu⟩ := hs
  refine Set.not_nonempty_iff_eq_empty.mp ?_
  rintro ⟨w,hw⟩
  have h : Stable (attach D F p K) (pair s t) (Sum.elim (fun _ => False) (fun _ => True)) := by
    rintro (a | a) ha (b | b) hb e
    · exact Iff.rfl
    · exact (hp (e.1 ▸ lmem.mp ha)).elim
    · exact (hp (e.1 ▸ lmem.mp hb)).elim
    · exact Iff.rfl
  exact ((conn_crit.mp hc).2 _ h _ (lmem.mpr hu) _ (rmem.mpr hw)).mpr trivial

theorem need_support (hc : ((attach D F p K).induce (pair s t)).Connected)
    (hp : p ∈ s) : t ∈ supported F K := by
  intro Q hQ hk w hw
  have h : Stable (attach D F p K) (pair s t) (Sum.elim (fun _ => True) Q) := by
    rintro (a | a) ha (b | b) hb e
    · exact Iff.rfl
    · exact iff_of_true trivial (hk _ (rmem.mp hb) e.2)
    · exact iff_of_true (hk _ (rmem.mp ha) e.2) trivial
    · exact hQ _ (rmem.mp ha) _ (rmem.mp hb) e
  exact ((conn_crit.mp hc).2 _ h _ (lmem.mpr hp) _ (rmem.mpr hw)).mp trivial

theorem enough_support (hs : s ∈ yes D p) (ht : t ∈ supported F K) :
    ((attach D F p K).induce (pair s t)).Connected := by
  refine conn_crit.mpr ⟨⟨inl p,lmem.mpr hs.2⟩,?_⟩
  intro P hP
  have hh (v : V ⊕ W) (hv : v ∈ pair s t) : P (inl p) ↔ P v := by
    cases v with
    | inl u =>
      exact (conn_crit.mp hs.1).2 (fun v => P (.inl v))
        (fun _ ha _ hb e => hP _ (lmem.mpr ha) _ (lmem.mpr hb) e) p hs.2 u (lmem.mp hv)
    | inr w =>
      refine ht (fun a => P (inl p) ↔ P (inr a)) ?_ ?_ w (rmem.mp hv)
      · intro a ha b hb e
        exact iff_congr Iff.rfl (hP _ (rmem.mpr ha) _ (rmem.mpr hb) e)
      · intro a ha hk
        exact hP _ (lmem.mpr hs.2) _ (rmem.mpr ha) ⟨rfl,hk⟩
  exact fun u hu v hv => (hh u hu).symm.trans (hh v hv)

theorem enough_left (hs : s ∈ connSets D) :
    ((attach D F p K).induce (pair s ∅)).Connected := by
  obtain ⟨⟨v,hv⟩,hh⟩ := conn_crit.mp hs
  refine conn_crit.mpr ⟨⟨_,lmem.mpr hv⟩,?_⟩
  intro P hP
  rintro (a | a) ha (b | b) hb
  · exact hh (fun u => P (inl u)) (fun _ hx _ hy e => hP _ (lmem.mpr hx) _ (lmem.mpr hy) e)
      a (lmem.mp ha) b (lmem.mp hb)
  · exact (Set.notMem_empty _ (rmem.mp hb)).elim
  · exact (Set.notMem_empty _ (rmem.mp ha)).elim
  · exact (Set.notMem_empty _ (rmem.mp ha)).elim

theorem enough_right (ht : t ∈ connSets F) :
    ((attach D F p K).induce (pair ∅ t)).Connected := by
  obtain ⟨⟨w,hw⟩,hh⟩ := conn_crit.mp ht
  refine conn_crit.mpr ⟨⟨_,rmem.mpr hw⟩,?_⟩
  intro P hP
  rintro (a | a) ha (b | b) hb
  · exact (Set.notMem_empty _ (lmem.mp ha)).elim
  · exact (Set.notMem_empty _ (lmem.mp ha)).elim
  · exact (Set.notMem_empty _ (lmem.mp hb)).elim
  · exact hh (fun u => P (inr u)) (fun _ hx _ hy e => hP _ (rmem.mpr hx) _ (rmem.mpr hy) e)
      a (rmem.mp ha) b (rmem.mp hb)

theorem attach_pair :
    ((attach D F p K).induce (pair s t)).Connected ↔
    (s,t) ∈ {∅} ×ˢ connSets F ∪ (no D p ×ˢ {∅} ∪ yes D p ×ˢ supported F K) := by
  constructor
  · intro hc
    by_cases hs : s.Nonempty
    · have hd := left_conn hc hs
      by_cases hp : p ∈ s
      · exact Or.inr (Or.inr ⟨⟨hd,hp⟩,need_support hc hp⟩)
      · exact Or.inr (Or.inl ⟨⟨hd,hp⟩,left_avoid hc hs hp⟩)
    · have he := Set.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact Or.inl ⟨rfl,right_only hc⟩
  · rintro (⟨hs,ht⟩ | ⟨hs,ht⟩ | ⟨hs,ht⟩)
    · have he : s = ∅ := hs
      subst s
      exact enough_right ht
    · have he : t = ∅ := ht
      subst t
      exact enough_left hs.1
    · exact enough_support hs ht

theorem attach_sets (D : SimpleGraph V) (F : SimpleGraph W) (p : V) (K : W → Prop) :
    connSets (attach D F p K) = Set.sumEquiv.symm ''
    ({∅} ×ˢ connSets F ∪ (no D p ×ˢ {∅} ∪ yes D p ×ˢ supported F K)) := by
  ext u
  constructor
  · intro hu
    have he : pair (Set.sumEquiv u).1 (Set.sumEquiv u).2 = u := Set.sumEquiv.symm_apply_apply u
    exact ⟨_,attach_pair.mp (show ((attach D F p K).induce
      (pair (Set.sumEquiv u).1 (Set.sumEquiv u).2)).Connected from he.symm ▸ hu),he⟩
  · rintro ⟨⟨s,t⟩,h,rfl⟩
    exact attach_pair.mpr h

variable (D F p K)

theorem N_eq : N D = ((connSets D).ncard : ℤ) := by
  rw [← Nat.card_coe_set_eq]
  rfl

theorem yes_eq : ((yes D p).ncard : ℤ) = H D p := (H_eq D p).symm

theorem empty_not : ∅ ∉ connSets D := fun h =>
  Set.not_nonempty_empty (conn_crit.mp h).1

variable [Finite V] [Finite W]

theorem no_eq : ((no D p).ncard : ℤ) = N D - H D p := by
  have he : no D p = connSets D \ yes D p := by
    ext s
    simp only [no,yes,Set.mem_ofPred_eq,Set.mem_sdiff]
    tauto
  rw [he,← yes_eq,N_eq,eq_sub_iff_add_eq,← Nat.cast_add]
  exact congrArg Nat.cast (Set.ncard_sdiff_add_ncard_of_subset
    (show yes D p ⊆ connSets D from fun _ h => h.1))

theorem N_attach :
    N (attach D F p K) = N F + (N D - H D p + H D p * (supported F K).ncard) := by
  have h1 : Disjoint ({∅} ×ˢ connSets F)
      (no D p ×ˢ {∅} ∪ yes D p ×ˢ supported F K) := by
    apply Set.disjoint_left.mpr
    rintro ⟨s,t⟩ ⟨hs,_⟩ (⟨hn,_⟩ | ⟨hy,_⟩)
    · exact empty_not D ((show s = ∅ from hs) ▸ hn.1)
    · exact empty_not D ((show s = ∅ from hs) ▸ hy.1)
  have h2 : Disjoint (no D p ×ˢ {∅}) (yes D p ×ˢ supported F K) := by
    apply Set.disjoint_left.mpr
    exact fun _ hn hy => hn.1.2 hy.1.2
  rw [N_eq,attach_sets,Set.ncard_image_of_injective _ Set.sumEquiv.symm.injective,
    Set.ncard_union_eq h1,Set.ncard_union_eq h2,Set.ncard_prod,Set.ncard_prod,Set.ncard_prod,
    Set.ncard_singleton,Set.ncard_singleton,one_mul,mul_one]
  push_cast
  rw [no_eq,yes_eq,N_eq F]

variable (x : W)

omit [Finite W] in
theorem original_support :
    supported E (fun w => w = x) = insert ∅ (yes E x) := by
  ext t
  constructor
  · intro h
    by_cases ht : t.Nonempty
    · have hx : x ∈ t := by
        by_contra hx
        obtain ⟨w,hw⟩ := ht
        exact h (fun _ => False) (fun _ _ _ _ _ => Iff.rfl)
          (fun _ hy he => hx (he ▸ hy)) w hw
      refine Or.inr ⟨conn_crit.mpr ⟨ht,?_⟩,hx⟩
      intro P hp
      have he := h (fun u => P x ↔ P u)
        (fun _ ha _ hb e => iff_congr Iff.rfl (hp _ ha _ hb e))
        (fun _ _ he => iff_of_eq (congrArg P he.symm))
      exact fun u hu v hv => (he u hu).symm.trans (he v hv)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp ht)
  · rintro (rfl | ⟨hc,hx⟩) P hp hk w hw
    · exact (Set.notMem_empty _ hw).elim
    · exact ((conn_crit.mp hc).2 P hp x hx w hw).mp (hk x hx rfl)

theorem N_original :
    N (original D E p x) = N D + N E + H D p * H E x := by
  change N (attach D E p (fun w => w = x)) = _
  have hn : ∅ ∉ yes E x := fun h => empty_not E h.1
  rw [N_attach,original_support,Set.ncard_insert_of_notMem hn]
  push_cast
  rw [yes_eq]
  ring

def trim : SimpleGraph W where
  Adj w z := w ≠ x ∧ z ≠ x ∧ E.Adj w z
  symm := ⟨fun _ _ ⟨hw,hz,e⟩ => ⟨hz,hw,e.symm⟩⟩
  loopless := ⟨fun _ h => E.loopless.irrefl _ h.2.2⟩

omit [Finite W] in
theorem trim_sets : connSets (trim E x) = insert {x} (no E x) := by
  ext t
  constructor
  · intro hc
    obtain ⟨hn,hh⟩ := conn_crit.mp hc
    by_cases hx : x ∈ t
    · have hp : Stable (trim E x) t (fun w => w = x) :=
        fun _ _ _ _ e => iff_of_false e.1 e.2.1
      exact Or.inl (Set.ext fun w => ⟨fun hw => (hh _ hp w hw x hx).mpr rfl,
        fun hw => (show w = x from hw).symm ▸ hx⟩)
    · refine Or.inr ⟨conn_crit.mpr ⟨hn,?_⟩,hx⟩
      exact fun P hp => hh P (fun _ ha _ hb e => hp _ ha _ hb e.2.2)
  · rintro (rfl | ⟨hc,hx⟩)
    · refine conn_crit.mpr ⟨⟨x,rfl⟩,?_⟩
      rintro P _ u hu v hv
      exact iff_of_eq (congrArg P ((show u = x from hu).trans (show v = x from hv).symm))
    · obtain ⟨hn,hh⟩ := conn_crit.mp hc
      refine conn_crit.mpr ⟨hn,?_⟩
      exact fun P hp => hh P (fun _ ha _ hb e => hp _ ha _ hb
        ⟨ne_of_mem_of_not_mem ha hx,ne_of_mem_of_not_mem hb hx,e⟩)

theorem N_trim : N (trim E x) = N E - H E x + 1 := by
  have hn : {x} ∉ no E x := fun h => h.2 rfl
  rw [N_eq,trim_sets,Set.ncard_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,no_eq]

omit [Finite W] in
theorem moved_support_iff (t : Set W) :
    t ∈ supported (trim E x) (fun w => w = x ∨ E.Adj x w) ↔
    (E.induce (insert x t)).Connected := by
  constructor
  · intro h
    refine conn_crit.mpr ⟨⟨x,Or.inl rfl⟩,?_⟩
    intro P hp
    have ht : ∀ w ∈ t, P x ↔ P w := by
      refine h (fun w => P x ↔ P w) ?_ ?_
      · intro a ha b hb e
        exact iff_congr Iff.rfl (hp _ (Or.inr ha) _ (Or.inr hb) e.2.2)
      · rintro w hw (rfl | e)
        · exact Iff.rfl
        · exact hp _ (Or.inl rfl) _ (Or.inr hw) e
    have hall (u : W) (hu : u ∈ insert x t) : P x ↔ P u := by
      rcases hu with rfl | hu
      · exact Iff.rfl
      · exact ht _ hu
    exact fun u hu v hv => (hall u hu).symm.trans (hall v hv)
  · intro hc Q hQ hk w hw
    let P : W → Prop := fun a => a = x ∨ Q a
    have hP : Stable E (insert x t) P := by
      intro a ha b hb e
      by_cases hax : a = x
      · subst a
        refine iff_of_true (Or.inl rfl) ?_
        rcases hb with he | ht
        · exact Or.inl he
        · exact Or.inr (hk _ ht (Or.inr e))
      by_cases hbx : b = x
      · subst b
        refine iff_of_true ?_ (Or.inl rfl)
        exact Or.inr (hk _ (ha.resolve_left hax) (Or.inr e.symm))
      · exact or_congr (iff_of_false hax hbx)
          (hQ _ (ha.resolve_left hax) _ (hb.resolve_left hbx) ⟨hax,hbx,e⟩)
    exact (((conn_crit.mp hc).2 P hP x (Or.inl rfl) w (Or.inr hw)).mp (Or.inl rfl)).elim
      (fun he => hk w hw (Or.inl he)) id

def erase (x : W) (t : Set W) := t \ {x}

omit [Finite W] in
theorem insert_erase {t : Set W} (ht : x ∈ t) : insert x (erase x t) = t := by
  ext w
  simp only [erase,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  by_cases hw : w = x
  · subst w
    simp [ht]
  · simp [hw]

omit [Finite W] in
theorem moved_support :
    supported (trim E x) (fun w => w = x ∨ E.Adj x w) =
      yes E x ∪ (erase x '' yes E x) := by
  ext t
  rw [moved_support_iff]
  constructor
  · intro hc
    by_cases hx : x ∈ t
    · rw [Set.insert_eq_of_mem hx] at hc
      exact Or.inl ⟨hc,hx⟩
    · refine Or.inr ⟨insert x t,⟨hc,Or.inl rfl⟩,?_⟩
      ext w
      simp only [erase,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
      by_cases hw : w = x
      · subst w
        simp [hx]
      · simp [hw]
  · rintro (⟨hc,hx⟩ | ⟨u,⟨hc,hx⟩,rfl⟩)
    · rwa [Set.insert_eq_of_mem hx]
    · rwa [insert_erase x hx]

theorem moved_support_card :
    ((supported (trim E x) (fun w => w = x ∨ E.Adj x w)).ncard : ℤ) = 2 * H E x := by
  have hdis : Disjoint (yes E x) (erase x '' yes E x) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨u,_,rfl⟩
    exact h.2.2 rfl
  have hi : Set.InjOn (erase x) (yes E x) := by
    intro u hu v hv he
    exact (insert_erase x hu.2).symm.trans ((congrArg (insert x) he).trans (insert_erase x hv.2))
  rw [moved_support, Set.ncard_union_eq hdis,hi.ncard_image,Nat.cast_add,yes_eq,two_mul]

theorem N_moved :
    N (moved D E p x) = N D - H D p + (N E - H E x) + 1 + 2 * H D p * H E x := by
  change N (attach D (trim E x) p (fun w => w = x ∨ E.Adj x w)) = _
  rw [N_attach,N_trim,moved_support_card]
  ring

theorem gain :
    N (moved D E p x) - N (original D E p x) = (H D p - 1) * (H E x - 1) := by
  rw [N_original,N_moved]
  ring

theorem strict_of_H (hp : 2 ≤ H D p) (hx : 2 ≤ H E x) :
    N (original D E p x) < N (moved D E p x) := by
  rw [N_original,N_moved]
  exact pull_strict _ _ _ _ hp hx

theorem two_le_H [Nontrivial V] (hD : D.Connected) : 2 ≤ H D p := by
  obtain ⟨u,hu⟩ := exists_ne p
  have h1 : {p} ∈ yes D p := by
    refine ⟨conn_crit.mpr ⟨⟨p,rfl⟩,?_⟩,rfl⟩
    exact fun P _ _ ha _ hb =>
      iff_of_eq (congrArg P ((show _ = p from ha).trans (show _ = p from hb).symm))
  have h2 : Set.univ ∈ yes D p := ⟨(induceUnivIso D).connected_iff.mpr hD,Set.mem_univ p⟩
  have hne : ({p} : Set V) ≠ Set.univ :=
    fun he => hu (show u ∈ ({p} : Set V) from he.symm ▸ Set.mem_univ _)
  have h := Set.one_lt_ncard_iff_nontrivial.mpr
    (show (yes D p).Nontrivial from ⟨_,h1,_,h2,hne⟩)
  rw [← yes_eq]
  omega

theorem N_strict [Nontrivial V] [Nontrivial W] (hD : D.Connected) (hE : E.Connected) :
    N (original D E p x) < N (moved D E p x) :=
  strict_of_H D E p x (two_le_H D p hD) (two_le_H E x hE)

theorem count_original :
    (Graph.count (original D E p x) : ℤ) =
    Graph.count D + (Graph.count E : ℤ) + H D p * H E x := N_original D E p x

theorem count_moved :
    (Graph.count (moved D E p x) : ℤ) =
    Graph.count D - H D p + (Graph.count E - H E x) + 1 + 2 * H D p * H E x :=
  N_moved D E p x

theorem count_strict [Nontrivial V] [Nontrivial W] (hD : D.Connected) (hE : E.Connected) :
    Graph.count (original D E p x) < Graph.count (moved D E p x) :=
  (Nat.cast_lt (α := ℤ)).mp (N_strict D E p x hD hE)

omit [Finite V] [Finite W] in
theorem original_components (h : (original D E p x).Connected) :
    D.Connected ∧ E.Connected := by
  have hu : pair (Set.univ : Set V) (Set.univ : Set W) = Set.univ := by
    ext u
    cases u <;> simp
  have hall : ((attach D E p (fun w => w = x)).induce
      (pair Set.univ Set.univ)).Connected := by
    rw [hu]
    exact (induceUnivIso _).connected_iff.mpr h
  have hd := left_conn hall ⟨p,Set.mem_univ _⟩
  have hs := need_support hall (Set.mem_univ p)
  rw [original_support] at hs
  rcases hs with he | hy
  · exact (Set.notMem_empty x ((show Set.univ = (∅ : Set W) from he) ▸ Set.mem_univ _)).elim
  · exact ⟨(induceUnivIso D).connected_iff.mp hd,(induceUnivIso E).connected_iff.mp hy.1⟩

theorem count_strict_of_connected [Nontrivial V] [Nontrivial W]
    (h : (original D E p x).Connected) :
    Graph.count (original D E p x) < Graph.count (moved D E p x) :=
  (original_components D E p x h).elim (count_strict D E p x)

end Diameter102.Pull
