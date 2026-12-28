import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CountBridge

namespace Diameter102.Graph
open SimpleGraph

/-- Cycle orientation and starting vertex are immaterial. -/
def OneCycle {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
    ∀ (v : V) (p : G.Walk v v), p.IsCycle → ∀ e, e ∈ p.edges ↔ e ∈ c.edges

def Eligible {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.Connected ∧ OneCycle G ∧ G.diam = d

noncomputable def count {V : Type} [Finite V] (G : SimpleGraph V) :=
  Nat.card {s : Set V // (G.induce s).Connected}

/-- Vertices 0..d on the path, d+1..d+l-1 inside the extra arc,
then pendant vertices at a. Used for 2 ≤ l ≤ n-d and a+j ≤ d. -/
def model (n d a j l : ℕ) : SimpleGraph (Fin n) :=
  fromRel fun x y =>
    (x.val + 1 = y.val ∧ y.val ≤ d) ∨
    (x.val = a ∧ y.val = d+1) ∨
    (d < x.val ∧ x.val + 1 = y.val ∧ y.val < d+l) ∨
    (x.val + 1 = d+l ∧ y.val = a+j) ∨
    (x.val = a ∧ d+l ≤ y.val)

def S (n d : ℕ) := model n d ((d-1)/2) 3 3
def T (n d : ℕ) := model n d ((d-3)/2) 3 3
def Four (n d : ℕ) := model n d ((d-1)/2) 2 2

def Listed {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  (n = d+2 ∧ Nonempty (G ≃g Four n d)) ∨
  (d+3 ≤ n ∧ (d % 2 = 0 ∨ d+5 ≤ n) ∧ Nonempty (G ≃g S n d)) ∨
  (d % 2 = 1 ∧ d+3 ≤ n ∧ n ≤ d+5 ∧ Nonempty (G ≃g T n d))

/-- Specification only. Every listed graph must itself be admissible. -/
def Full : Prop := ∀ (d n : ℕ), 25 ≤ d → d+2 ≤ n →
  (∃ G : SimpleGraph (Fin n), Eligible G d ∧ 8 * (count G : ℤ) = optimum d (n-d)) ∧
  (∀ G : SimpleGraph (Fin n),
    (Eligible G d → 8 * (count G : ℤ) ≤ optimum d (n-d)) ∧
    ((Eligible G d ∧ 8 * (count G : ℤ) = optimum d (n-d)) ↔ Listed d G)) ∧
  (d % 2 = 1 → n = d+5 → ¬ Nonempty (S n d ≃g T n d))

theorem bridge_iff_off {V : Type} {G : SimpleGraph V} (hG : OneCycle G)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ e ∉ c.edges := by
  obtain ⟨w, r, _, h⟩ := hG
  rw [isBridge_iff_forall_cycle_notMem he]
  exact ⟨fun H => H c hc, fun H u p hp hem => H ((h v c hc e).mpr ((h u p hp e).mp hem))⟩

end Diameter102.Graph
