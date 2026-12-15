module

public import Brocard.FromSpectral
public import OAI.NumberTheory.Beal.SpectralBound.Inequality

@[expose] public section

open OAI.NumberTheory.Beal

set_option autoImplicit false

namespace Brocard

/-- The indices at which a factorial plus one is square (Erdős 398). -/
theorem indices :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} = {4, 5, 7} :=
  Kernel.of_spectral Spectral.inequality

/-- The complete nonnegative solution set in both coordinates. -/
theorem pairs (n m : ℕ) : n.factorial + 1 = m ^ 2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  Kernel.fiber_classification_of_comparison
    (FiberCalc.signed_of_global
      (Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge)) n m

end Brocard
