import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.MaxPowDiv
import FluxionalInversion.ExpandingBranches

namespace FluxionalInversion

/-- Exact E-cylinder arithmetic: `x = 8q+3`. -/
theorem isE_iff_exists (x : Int) :
    IsE x ↔ ∃ q : Int, x = 8 * q + 3 := by
  constructor
  · intro h
    refine ⟨x / 8, ?_⟩
    dsimp [IsE] at h
    omega
  · rintro ⟨q, rfl⟩
    simp [IsE]

/-- Exact F-cylinder arithmetic: `x = 16q+15`. -/
theorem isF_iff_exists (x : Int) :
    IsF x ↔ ∃ q : Int, x = 16 * q + 15 := by
  constructor
  · intro h
    refine ⟨x / 16, ?_⟩
    dsimp [IsF] at h
    omega
  · rintro ⟨q, rfl⟩
    simp [IsF]

/-- Exact G-cylinder arithmetic: `x = 16q+13`. -/
theorem isG_iff_exists (x : Int) :
    IsG x ↔ ∃ q : Int, x = 16 * q + 13 := by
  constructor
  · intro h
    refine ⟨x / 16, ?_⟩
    dsimp [IsG] at h
    omega
  · rintro ⟨q, rfl⟩
    simp [IsG]

/-- On E, the first affine numerator has the exact factorization
`9*x - 1 = 2 * (36*q+13)`, with the residual factor odd. -/
theorem E_first_factorization {x q : Int}
    (hx : x = 8 * q + 3) :
    9 * x - 1 = 2 * (36 * q + 13) ∧ (36 * q + 13) % 2 = 1 := by
  subst x
  constructor <;> omega

/-- On F, the first affine numerator has exactly one factor of two,
and the next `+1` has exactly two factors of two. -/
theorem F_factorizations {x q : Int}
    (hx : x = 16 * q + 15) :
    9 * x - 1 = 2 * (72 * q + 67) ∧
    (72 * q + 67) % 2 = 1 ∧
    (72 * q + 68) = 4 * (18 * q + 17) ∧
    (18 * q + 17) % 2 = 1 := by
  subst x
  constructor
  · ring
  constructor
  · omega
  constructor
  · ring
  · omega

/-- On G, the first affine numerator has exactly two factors of two,
and the next `+1` has exactly one factor of two. -/
theorem G_factorizations {x q : Int}
    (hx : x = 16 * q + 13) :
    9 * x - 1 = 4 * (36 * q + 29) ∧
    (36 * q + 29) % 2 = 1 ∧
    (36 * q + 30) = 2 * (18 * q + 15) ∧
    (18 * q + 15) % 2 = 1 := by
  subst x
  constructor
  · ring
  constructor
  · omega
  constructor
  · ring
  · omega

end FluxionalInversion
