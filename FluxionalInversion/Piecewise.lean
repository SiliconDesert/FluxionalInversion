import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.MaxPowDiv
import FluxionalInversion.Basic

namespace FluxionalInversion

/-- Quotient/remainder reconstruction specialized to remainder 1 modulo 2. -/
theorem odd_reconstruct (x : Int) (hodd : x % 2 = 1) :
    x = 2 * (x / 2) + 1 := by
  omega

/-- On even inputs the map is ordinary halving. -/
theorem T_even (x : Int) (heven : x % 2 = 0) :
    T x = x / 2 := by
  simp [T, heven]

/-- Canonical formula on positive odd inputs. -/
theorem T_pos_odd (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    T x = -(9 * x - 1) / 2 := by
  have hrecon := odd_reconstruct x hodd
  rw [T, abs_of_pos hx, hodd]
  omega

/-- Canonical formula on negative odd inputs. -/
theorem T_neg_odd (x : Int) (hx : x < 0) (hodd : x % 2 = 1) :
    T x = (1 - x) / 2 := by
  have hrecon := odd_reconstruct x hodd
  rw [T, abs_of_neg hx, hodd]
  omega

end FluxionalInversion
