import ArcCards

namespace Diameter102.Pull

open SimpleGraph Sum Diameter102.Cycle

variable {V W : Type} (D : SimpleGraph V) (E : SimpleGraph W) (p : V) (x : W)

/-- Join two graphs by the single bridge p-x. -/
def original : SimpleGraph (V ⊕ W) where
  Adj
  | inl u, inl v => D.Adj u v
  | inl u, inr w => u = p ∧ w = x
  | inr w, inl v => v = p ∧ w = x
  | inr w, inr z => E.Adj w z
  symm := ⟨fun {a b} => by cases a <;> cases b; exacts [Adj.symm, id, id, Adj.symm]⟩
  loopless := ⟨fun a => by cases a; exacts [D.loopless.irrefl _, E.loopless.irrefl _]⟩

/-- Identify x with p for all edges of E, keeping the old label x as a leaf of p. -/
def moved : SimpleGraph (V ⊕ W) where
  Adj
  | inl u, inl v => D.Adj u v
  | inl u, inr w => u = p ∧ (w = x ∨ E.Adj x w)
  | inr w, inl v => v = p ∧ (w = x ∨ E.Adj x w)
  | inr w, inr z => w ≠ x ∧ z ≠ x ∧ E.Adj w z
  symm := ⟨fun {a b} => by
    cases a <;> cases b
    · exact Adj.symm
    · exact id
    · exact id
    · exact fun ⟨hw,hz,e⟩ => ⟨hz,hw,e.symm⟩⟩
  loopless := ⟨fun a => by
    cases a
    · exact D.loopless.irrefl _
    · exact fun h => (E.loopless.irrefl _) h.2.2⟩
