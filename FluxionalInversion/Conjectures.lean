import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.MaxPowDiv
import FluxionalInversion.ReturnMap

namespace FluxionalInversion

/-- The reduced descent conjecture on positive odd states. -/
def FluxionalDescent : Prop :=
  ∀ x : Int, 1 < x → x % 2 = 1 → ∃ n : Nat, Nat.iterate B n x < x

/-- The headline reachability conjecture. -/
def FluxionalInversionConjecture : Prop :=
  ∀ x : Int, x ≠ 0 → Reaches x 1

end FluxionalInversion
