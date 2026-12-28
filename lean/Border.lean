import Spine

namespace Diameter102.Graph
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {d : ℕ}

/-- Every bridge with a diametral pair on the p-side ends at a leaf. -/
def NoBranch (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ p x u v, G.Adj p x → G.IsBridge s(p,x) → G.dist u v = d →
    (G.deleteEdges {s(p,x)}).Reachable p u →
    (G.deleteEdges {s(p,x)}).Reachable p v → (G.neighborSet x).Subsingleton

theorem leaves_out (hc : G.Connected) {s : Set V} (hs : s.Nonempty)
    (hb : ∀ x ∈ s, ∀ y ∉ s, G.Adj x y → (G.neighborSet y).Subsingleton) :
    ∀ y ∉ s, (G.neighborSet y).Subsingleton := by
  let B := fun y => y ∈ s ∨ ((G.neighborSet y).Subsingleton ∧ ∃ x ∈ s, G.Adj x y)
  have step (x y : V) (h : B x) (he : G.Adj x y) : B y := by
    rcases h with hx|⟨ht,z,hz,hzx⟩
    · by_cases hy : y ∈ s
      · exact Or.inl hy
      exact Or.inr ⟨hb x hx y hy he,x,hx,he⟩
    · exact Or.inl ((ht hzx.symm he) ▸ hz)
  obtain ⟨z,hz⟩ := hs
  intro y hy
  obtain ⟨w⟩ := hc z y
  have H : B y := by
    have hz2 : B z := Or.inl hz
    clear hy hz
    induction w with
    | nil => exact hz2
    | cons h _ ih =>
      exact ih (step _ _ hz2 h)
  exact (H.resolve_left hy).1

theorem Spine.exits (P : Spine G d) (hc : G.Connected) (hu : OneCycle G) (hb : NoBranch G d) :
    ∃ (i : Fin (d+1)) (x : V), x ∉ Set.range P.f ∧ G.Adj (P.f i) x ∧ ¬G.IsBridge s(P.f i,x) := by
  classical
  by_contra! bad
  have hl := leaves_out hc (Set.range_nonempty P.f) (by
    rintro _ ⟨i,rfl⟩ y hy h
    exact hb _ _ _ _ h (bad i y hy h) P.far (P.reach hy _ i _) (P.reach hy _ i _))
  obtain ⟨u,c,hc',_⟩ := hu
  have total (x : V) (hx : x ∈ c.support) : x ∈ Set.range P.f := by
    by_contra h
    have hq := hc'.rotate hx
    exact hq.snd_ne_penultimate (hl x h (Walk.adj_snd hq.not_nil) (Walk.adj_penultimate hq.not_nil).symm)
  let I := {i | P.f i ∈ c.support}
  obtain ⟨i,hi⟩ := total u c.start_mem_support
  have him : i ∈ I := by change P.f i ∈ c.support; rw [hi]; exact c.start_mem_support
  obtain ⟨k,hk,hmax⟩ := (Set.toFinite I).exists_maximalFor Fin.val I ⟨i,him⟩
  change P.f k ∈ c.support at hk
  have only (y : V) (hy : y ∈ c.support) (he : G.Adj (P.f k) y) :
      ∃ i : Fin (d+1), i.val+1 = k.val ∧ P.f i = y := by
    obtain ⟨i,rfl⟩ := total y hy
    have h1 := P.chord k i he
    have h2 := hmax (show i ∈ I from hy)
    exact ⟨i,by omega,rfl⟩
  have hq := hc'.rotate hk
  obtain ⟨a,ha,ha'⟩ := only _ ((c.mem_support_rotate_iff _ hk).mp
    ((c.rotate _ hk).getVert_mem_support _)) (Walk.adj_snd hq.not_nil)
  obtain ⟨b,hb,hb'⟩ := only _ ((c.mem_support_rotate_iff _ hk).mp
    ((c.rotate _ hk).getVert_mem_support _)) (Walk.adj_penultimate hq.not_nil).symm
  apply hq.snd_ne_penultimate
  exact ha'.symm.trans ((congrArg P.f (show a = b by omega)).trans hb')

end Diameter102.Graph
