import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.MaxPowDiv
import FluxionalInversion.Piecewise

namespace FluxionalInversion

/-- Remove all factors of two from a natural number. -/
def oddPartNat (n : Nat) : Nat :=
  n.divMaxPow 2

/-- Signed odd part. Zero is sent to zero. -/
def oddPart (x : Int) : Int :=
  Int.sign x * (oddPartNat x.natAbs : Int)

/-- One accelerated step: apply `T`, then remove all powers of two. -/
def A (x : Int) : Int :=
  oddPart (T x)

/-- Positive-odd return map: two accelerated steps. -/
def B (x : Int) : Int :=
  A (A x)

end FluxionalInversion
