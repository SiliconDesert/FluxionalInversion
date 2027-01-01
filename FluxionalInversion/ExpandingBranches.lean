import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.MaxPowDiv
import FluxionalInversion.ReturnMap

namespace FluxionalInversion

/-- The strongest locally expanding return branch. -/
def IsE (x : Int) : Prop := x % 8 = 3

/-- The `(k,l) = (1,2)` locally expanding return branch. -/
def IsF (x : Int) : Prop := x % 16 = 15

/-- The `(k,l) = (2,1)` locally expanding return branch. -/
def IsG (x : Int) : Prop := x % 16 = 13

/-- Algebraic affine map associated with branch E. -/
def E (x : Int) : Int := (9 * x + 1) / 4

/-- Algebraic affine map associated with branch F. -/
def F (x : Int) : Int := (9 * x + 1) / 8

/-- Algebraic affine map associated with branch G. -/
def G (x : Int) : Int := (9 * x + 3) / 8

/-- E is strictly increasing relative to the identity on positive inputs. -/
theorem E_expands (x : Int) (hx : 0 < x) : x < E x := by
  simp [E]
  omega

/-- F is strictly increasing relative to the identity on positive inputs. -/
theorem F_expands (x : Int) (hx : 0 < x) (h : IsF x) : x < F x := by
  unfold IsF at h
  simp [F]
  omega

/-- G is strictly increasing relative to the identity on positive inputs. -/
theorem G_expands (x : Int) (hx : 0 < x) (h : IsG x) : x < G x := by
  unfold IsG at h
  simp [G]
  omega

end FluxionalInversion
