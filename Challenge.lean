module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Insert

/-!
# Brocard's problem (Erdős 398)

This module contains only the two questions compared by Comparator.
No proof file imports this module.
-/

namespace Brocard

/-- Exactly three indices produce squares after adding one. -/
public theorem indices :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} = {4, 5, 7} := by
  sorry

/-- The same assertion with the square roots specified. -/
public theorem pairs (n m : ℕ) : n.factorial + 1 = m ^ 2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  sorry

end Brocard
