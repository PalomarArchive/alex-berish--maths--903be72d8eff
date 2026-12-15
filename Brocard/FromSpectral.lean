module

public import Brocard.End
public import Brocard.FiberGlobal
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.Bridge

@[expose] public section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

namespace Brocard.Kernel

theorem of_spectral (s : Spectral.SpectralInequality) :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} = {4, 5, 7} :=
  exact_of_signed (FiberCalc.signed_of_global (global_of_spectral s localBridge))

end Brocard.Kernel
