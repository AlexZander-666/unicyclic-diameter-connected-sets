import Target
import TwoTails

namespace Diameter102.Cycle

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {s : Set V} {n : ℕ}

def Stable (G : SimpleGraph V) (s : Set V) (P : V → Prop) :=
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → (P u ↔ P v)

theorem conn_crit : (G.induce s).Connected ↔ s.Nonempty ∧
    ∀ P, Stable G s P → ∀ u ∈ s, ∀ v ∈ s, (P u ↔ P v) := by
  rw [connected_iff, Set.nonempty_coe_sort, and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro h P hp u hu v hv
    obtain ⟨p⟩ := h ⟨u,hu⟩ ⟨v,hv⟩
    exact Walk.recOn (motive := fun a b _ => P a.val ↔ P b.val) p
      (fun {_} => Iff.rfl) (fun {a b _} e _ ih => (hp a a.2 b b.2 e).trans ih)
  · intro h u v
    let P : V → Prop := fun x => ∃ hx : x ∈ s, (G.induce s).Reachable u ⟨x,hx⟩
    have hp : Stable G s P := by
      intro x hx y hy e
      have e' : (G.induce s).Adj ⟨x,hx⟩ ⟨y,hy⟩ := e
      exact ⟨fun ⟨_,h⟩ => ⟨hy,h.trans e'.reachable⟩, fun ⟨_,h⟩ => ⟨hx,h.trans e'.symm.reachable⟩⟩
    obtain ⟨_,p⟩ := (h P hp u u.2 v v.2).mp ⟨u.2, Reachable.rfl⟩
    exact p

def Band (t : Set (Fin n)) : Prop :=
  ∀ i ∈ t, ∀ k ∈ t, ∀ j : Fin n, i.val ≤ j.val → j.val ≤ k.val → j ∈ t

theorem band_endpoints {t : Set (Fin n)} (h : t.Nonempty) (hc : Band t) :
    ∃ i k : Fin n, i.val ≤ k.val ∧ ∀ j : Fin n, j ∈ t ↔ i.val ≤ j.val ∧ j.val ≤ k.val := by
  classical
  have hn := Set.toFinset_nonempty.mpr h
  let i := t.toFinset.min' hn
  let k := t.toFinset.max' hn
  have hi : i ∈ t := Set.mem_toFinset.mp (Finset.min'_mem _ _)
  have hk : k ∈ t := Set.mem_toFinset.mp (Finset.max'_mem _ _)
  have hl (j) (hj : j ∈ t) : i.val ≤ j.val :=
    Finset.min'_le _ _ (Set.mem_toFinset.mpr hj)
  have hr (j) (hj : j ∈ t) : j.val ≤ k.val :=
    Finset.le_max' _ _ (Set.mem_toFinset.mpr hj)
  exact ⟨i,k,hl k hk,fun j => ⟨fun hj => ⟨hl j hj,hr j hj⟩,fun hj => hc _ hi _ hk _ hj.1 hj.2⟩⟩

theorem band_segment {t : Set (Fin n)} (h : t.Nonempty) (hc : Band t)
    (hz : ∀ i ∈ t, 0 < i.val) : t ∈ Set.range segment := by
  obtain ⟨i,k,hle,hiff⟩ := band_endpoints h hc
  have hi := hz i ((hiff i).mpr ⟨le_rfl,hle⟩)
  refine ⟨⟨k,⟨i.val-1,by omega⟩⟩,?_⟩
  ext j
  rw [hiff j]
  simp only [segment, Set.mem_ofPred_eq]
  omega

theorem band_run {t : Set (Fin n)} (h : t.Nonempty) (hc : Band t) :
    t ∈ Set.range run := by
  obtain ⟨i,k,hle,hiff⟩ := band_endpoints h hc
  refine ⟨⟨⟨k.val+1,by omega⟩,⟨i.val,by simp; omega⟩⟩,?_⟩
  ext j
  rw [hiff j]
  simp only [run, Set.mem_ofPred_eq]
  omega

def Step (t : Set (Fin n)) (P : Fin n → Prop) :=
  ∀ i ∈ t, ∀ j ∈ t, i.val+1 = j.val → (P i ↔ P j)

theorem steps {t : Set (Fin n)} {P : Fin n → Prop} (h : Step t P)
    (i j : Fin n) (hle : i.val ≤ j.val)
    (hmem : ∀ k : Fin n, i.val ≤ k.val → k.val ≤ j.val → k ∈ t) : P i ↔ P j := by
  refine Nat.decreasingInduction' (P := fun k => ∀ hk : k < n, P ⟨k,hk⟩ ↔ P j)
    ?_ hle (fun _ => Iff.rfl) i.isLt
  intro k hk hki ih hk'
  exact (h _ (hmem _ hki hk.le) ⟨k+1, by omega⟩ (hmem _ (by simp; omega) hk) rfl).trans
    (ih (by omega))

theorem steps_band {t : Set (Fin n)} {P : Fin n → Prop} (h : Step t P) (hc : Band t)
    (i : Fin n) (hi : i ∈ t) (j : Fin n) (hj : j ∈ t) : P i ↔ P j := by
  rcases le_total i.val j.val with hle | hle
  · exact steps h i j hle (hc _ hi _ hj)
  · exact (steps h j i hle (hc _ hj _ hi)).symm

def circle (n : ℕ) : SimpleGraph (Fin n) := fromRel fun i j =>
  i.val+1 = j.val ∨ (i.val+1 = n ∧ j.val = 0)

theorem circle_step {t : Set (Fin n)} {P : Fin n → Prop} (h : Stable (circle n) t P) :
    Step t P := fun i hi j hj he => h i hi j hj
      ((fromRel_adj _ _ _).mpr ⟨by omega,Or.inl (Or.inl he)⟩)

theorem split_stable {t : Set (Fin n)} (a b : Fin n) (hab : a.val ≤ b.val)
    (ha : a ∉ t) (hb : b ∉ t) :
    Stable (circle n) t (fun i => a.val < i.val ∧ i.val < b.val) := by
  intro i hi j hj e
  have hai : i ≠ a := ne_of_mem_of_not_mem hi ha
  have haj : j ≠ a := ne_of_mem_of_not_mem hj ha
  have hbi : i ≠ b := ne_of_mem_of_not_mem hi hb
  have hbj : j ≠ b := ne_of_mem_of_not_mem hj hb
  rw [circle, fromRel_adj] at e
  omega

theorem circle_to_arcs {t : Set (Fin n)} (h : ((circle n).induce t).Connected) : t ∈ arcs n := by
  obtain ⟨hn,hc⟩ := conn_crit.mp h
  obtain ⟨v,hv⟩ := hn
  let z := first v
  have hz : z.val = 0 := rfl
  by_cases h0 : z ∈ t
  · by_cases ht : t = Set.univ
    · exact Or.inl ht
    have hn : tᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa using ht)
    have hb : Band tᶜ := by
      intro i hi k hk j hij hjk hj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      have hjk' : j ≠ k := ne_of_mem_of_not_mem hj hk
      have hd := hc _ (split_stable i k (by omega) hi hk) z h0 j hj
      omega
    obtain ⟨p,hp⟩ := band_segment hn hb (fun i hi => by
      have : z ≠ i := ne_of_mem_of_not_mem h0 hi
      omega)
    exact Or.inr (Or.inr ⟨p, by simp [hp]⟩)
  · refine Or.inr (Or.inl (band_segment ⟨v,hv⟩ ?_ (fun i hi => by
      have : i ≠ z := ne_of_mem_of_not_mem hi h0
      omega)))
    intro i hi k hk j hij hjk
    by_contra hj
    have hji : i ≠ j := ne_of_mem_of_not_mem hi hj
    have hjk' : k ≠ j := ne_of_mem_of_not_mem hk hj
    have hiz : i ≠ z := ne_of_mem_of_not_mem hi h0
    have hd := hc _ (split_stable z j (by omega) h0 hj) i hi k hk
    omega

theorem compl_connected (p : Gap n) : ((circle n).induce (segment p)ᶜ).Connected := by
  let z := first p.1
  let w : Fin n := ⟨n-1, by have := p.1.isLt; omega⟩
  have hz : z.val = 0 := rfl
  have hw : w.val = n-1 := rfl
  have hz' : z ∈ (segment p)ᶜ := zero_not_mem _ _
  refine conn_crit.mpr ⟨⟨z,hz'⟩,?_⟩
  intro P hP
  have h (i : Fin n) (hi : i ∈ (segment p)ᶜ) : P z ↔ P i := by
    change ¬(p.2.val < i.val ∧ i.val ≤ p.1.val) at hi
    by_cases hi' : i.val ≤ p.2.val
    · apply steps (circle_step hP) z i (by omega)
      intro k _ hk he
      exact (not_lt_of_ge (hk.trans hi')) he.1
    · have hf : w ∈ (segment p)ᶜ := fun he => by have := he.2; omega
      have e : (circle n).Adj w z := (fromRel_adj _ _ _).mpr
        ⟨by omega,Or.inl (Or.inr ⟨by omega,hz⟩)⟩
      refine (hP w hf z hz' e).symm.trans (steps (circle_step hP) i w (by omega) ?_).symm
      intro k hk _ he
      have := he.2
      omega
  exact fun i hi j hj => (h i hi).symm.trans (h j hj)

theorem circle_iff (hn : 0 < n) (t : Set (Fin n)) :
    ((circle n).induce t).Connected ↔ t ∈ arcs n := by
  refine ⟨circle_to_arcs,?_⟩
  rintro (rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩)
  · exact conn_crit.mpr ⟨⟨⟨0,hn⟩,Set.mem_univ _⟩,fun _ h =>
      steps_band (circle_step h) (fun _ _ _ _ _ _ _ => Set.mem_univ _)⟩
  · refine conn_crit.mpr ⟨segment_nonempty p,fun _ h => steps_band (circle_step h) ?_⟩
    intro i hi j hj k hik hkj
    exact ⟨hi.1.trans_le hik, hkj.trans hj.2⟩
  · exact compl_connected p

end Diameter102.Cycle
