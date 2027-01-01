import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.MaxPowDiv

namespace FluxionalInversion

/-- The original fluxional inversion map on the integers. -/
def T (x : Int) : Int :=
  x / 2 + (x % 2) * (-3 * x + 1 - 2 * |x|)

/-- `x` eventually reaches `y` under iteration of `T`. -/
def Reaches (x y : Int) : Prop :=
  ∃ n : Nat, Nat.iterate T n x = y

/-- Membership in the distinguished four-cycle. -/
def Terminal (x : Int) : Prop :=
  x = 1 ∨ x = -4 ∨ x = -2 ∨ x = -1

@[simp] theorem T_zero : T 0 = 0 := by
  norm_num [T]

@[simp] theorem T_one : T 1 = -4 := by
  norm_num [T]

@[simp] theorem T_neg_four : T (-4) = -2 := by
  norm_num [T]

@[simp] theorem T_neg_two : T (-2) = -1 := by
  norm_num [T]

@[simp] theorem T_neg_one : T (-1) = 1 := by
  norm_num [T]

theorem terminal_cycle :
    T 1 = -4 ∧ T (-4) = -2 ∧ T (-2) = -1 ∧ T (-1) = 1 := by
  norm_num [T]

theorem reaches_refl (x : Int) : Reaches x x := by
  refine ⟨0, ?_⟩
  simp [Reaches]

theorem reaches_trans {x y z : Int}
    (hxy : Reaches x y) (hyz : Reaches y z) : Reaches x z := by
  rcases hxy with ⟨m, hm⟩
  rcases hyz with ⟨n, hn⟩
  refine ⟨n + m, ?_⟩
  rw [Function.iterate_add_apply]
  rw [hm, hn]

end FluxionalInversion
