import Border
namespace Diameter102.Graph
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {d : ℕ}

/-- The extra arc is indexed by its internal vertices, starting at zero. -/
structure Detour (P : Spine G d) (a b : Fin (d+1)) (l : ℕ) where
  L : 2 ≤ l
  girth : a = b → 3 ≤ l
  short : b.val ≤ a.val+l
  u : ℕ → V
  start : G.Adj (P.f a) (u 0)
  finish : G.Adj (u (l-2)) (P.f b)
  step : ∀ i, i+2 < l → G.Adj (u i) (u (i+1))
  off : ∀ i, i+1 < l → u i ∉ Set.range P.f
  inj : ∀ i k, i+1 < l → k+1 < l → u i = u k → i = k

theorem make_detour (P : Spine G d) (a b : Fin (d+1)) (x : V) (hx : x ∉ Set.range P.f)
    (he : G.Adj (P.f a) x) (F : SimpleGraph V) (hf : F ≤ G) (hne : ¬ F.Adj x (P.f a))
    (hc : F.Connected) (hmin : ∀ i, F.dist x (P.f b) ≤ F.dist x (P.f i)) :
    ∃ l, Nonempty (Detour P a b l) := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x (P.f b)
  have hpos := hc.pos_dist_of_ne (show x ≠ P.f b from fun h => hx ⟨b,h.symm⟩)
  have hq := dist_le (w.mapLe hf)
  rw [Walk.length_mapLe] at hq
  have hstep : G.dist (P.f a) (P.f b) ≤ w.length+1 := by
    have ht := dist_le (Walk.cons he (w.mapLe hf))
    rw [Walk.length_cons,Walk.length_mapLe] at ht
    exact ht
  refine ⟨w.length+1,⟨⟨by omega,?_,?_,w.getVert,?_,?_,?_,?_,?_⟩⟩⟩
  · intro h
    subst b
    by_contra h'
    exact hne (dist_eq_one_iff_adj.mp (by omega))
  · have := P.lower a b
    omega
  · simpa using he
  · have e := hf (w.adj_getVert_succ (i:=w.length+1-2) (by omega))
    rwa [show w.length+1-2+1 = w.length by omega, w.getVert_length] at e
  · intro i hi
    exact hf (w.adj_getVert_succ (by omega))
  · intro i hi hm
    obtain ⟨k,hk⟩ := hm
    have h := hmin k
    rw [hk] at h
    have hh := dist_le (w.take i)
    rw [Walk.take_length,inf_eq_left.mpr (by omega : i ≤ w.length)] at hh
    omega
  · intro i k hi hk hh
    exact (w.isPath_of_length_eq_dist hw).getVert_injOn
      (show i ≤ w.length by omega) (show k ≤ w.length by omega) hh

theorem detour_exists (h : Eligible G d) (hb : NoBranch G d) :
    ∃ (P : Spine G d) (a b : Fin (d+1)) (l : ℕ), a.val ≤ b.val ∧ Nonempty (Detour P a b l) := by
  classical
  obtain ⟨P⟩ := spine_exists h
  obtain ⟨a,x,hx,he,hbr⟩ := P.exits h.1 h.2.1 hb
  let F := G.deleteEdges {s(P.f a,x)}
  have hc : F.Connected := h.1.connected_delete_edge_of_not_isBridge hbr
  have hf : F ≤ G := deleteEdges_le _
  have hn : ¬ F.Adj x (P.f a) := by
    simp [F,deleteEdges_adj,Sym2.eq_swap]
  obtain ⟨b,_,hm⟩ := Finset.exists_min_image Finset.univ (fun i => F.dist x (P.f i))
    Finset.univ_nonempty
  rcases le_total a.val b.val with hab|hab
  · obtain ⟨l,hl⟩ := make_detour P a b x hx he F hf hn hc (fun i => hm i (Finset.mem_univ i))
    exact ⟨P,a,b,l,hab,hl⟩
  · have he' : P.flip.f a.rev = P.f a := by simp [Spine.flip]
    have hb' : P.flip.f b.rev = P.f b := by simp [Spine.flip]
    have hx' : x ∉ Set.range P.flip.f := by
      rintro ⟨i,hi⟩
      exact hx ⟨i.rev,hi⟩
    obtain ⟨l,hl⟩ := make_detour P.flip a.rev b.rev x hx' (by rwa [he']) F hf
      (by rwa [he']) hc (fun i => by rw [hb']; exact hm i.rev (Finset.mem_univ _))
    exact ⟨P.flip,a.rev,b.rev,l,by simp only [Fin.val_rev]; omega,hl⟩
end Diameter102.Graph
