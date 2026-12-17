module

public import Matching.Base

@[expose] public section

namespace Batch
abbrev Hist (B q : ℕ) := Fin B → Fin q
/-- A tuple e has one vertex (p, e p) for every part p. -/
def Apart {P V : Type} (e f : P → V) : Prop := ∀ u, e u ≠ f u

structure Game (B q : ℕ) (R P V : Type) where
  edge : Hist B q → Fin B → Fin q → R → P → V
  online : ∀ w w' i, (∀ j < i, w j = w' j) → ∀ c r, edge w i c r = edge w' i c r
  simple : ∀ w i j c d r t, edge w i c r = edge w j d t → i = j ∧ c = d ∧ r = t
  marker : ∀ w i c d r, ¬ Apart (edge w i c r) (edge w i d r)
  within : ∀ w i c r t, r ≠ t → Apart (edge w i c r) (edge w i c t)
  future : ∀ w i j, i < j → ∀ c d r t, Apart (edge w i c r) (edge w j d t) ↔ c = w i

end Batch
