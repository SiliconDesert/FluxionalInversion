import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import FluxionalInversion.Reduction

namespace FluxionalInversion

/-- `D_n`: the sum of the first `n` exponents. -/
def sumD (d : Nat → Nat) (n : Nat) : Nat := ∑ j ∈ Finset.range n, d j

/-- `C_n`: the affine term of the iterate identity. -/
def sumC (d : Nat → Nat) (c : Nat → Int) (n : Nat) : Int :=
  ∑ j ∈ Finset.range n, 9^(n-1-j) * c j * 2^(sumD d j)

theorem sumC_succ (d : Nat → Nat) (c : Nat → Int) (n : Nat) :
    sumC d c (n+1) = 9 * sumC d c n + c n * 2^(sumD d n) := by
  unfold sumC
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show n+1-1-j = (n-1-j)+1 by omega, pow_succ]
    ring
  · simp

/-- Finite iterate identity for any recurrence `2^d_j x_{j+1} = 9 x_j + c_j`. -/
theorem iterate_identity (x : Nat → Int) (d : Nat → Nat) (c : Nat → Int) (n : Nat)
    (h : ∀ j, j < n → 2^(d j) * x (j+1) = 9 * x j + c j) :
    2^(sumD d n) * x n = 9^n * x 0 + sumC d c n := by
  induction n with
  | zero => simp [sumD, sumC]
  | succ n ih =>
    have e : sumD d (n+1) = sumD d n + d n := Finset.sum_range_succ _ _
    rw [sumC_succ, e, pow_add, pow_succ]
    linear_combination (2 : Int)^(sumD d n) * h n (by omega)
      + 9 * ih (fun j hj => h j (by omega))

/-- `(2^D_r - 9^r) x_0 ≤ C_r` whenever `x_0 ≤ x_r`. -/
theorem crossing_minimum_bound (x : Nat → Int) (d : Nat → Nat) (c : Nat → Int) (r : Nat)
    (h : ∀ j, j < r → 2^(d j) * x (j+1) = 9 * x j + c j) (hmin : x 0 ≤ x r) :
    (2^(sumD d r) - 9^r) * x 0 ≤ sumC d c r := by
  have e := iterate_identity x d c r h
  have m := mul_le_mul_of_nonneg_left hmin
    (show (0 : Int) ≤ 2^(sumD d r) by positivity)
  linarith

/-- `k = v₂(9x-1)`. -/
def stepK (x : Int) : Nat := (Nat.maxPowDvdDiv 2 (9*x-1).natAbs).1

/-- `l = v₂(m+1)`, where `m` is the odd part of `9x-1`. -/
def stepL (x : Int) : Nat :=
  (Nat.maxPowDvdDiv 2 (oddPart (9*x-1) + 1).natAbs).1

private theorem two_pow_mul_oddPart (y : Int) (hy : 0 < y) :
    2^(Nat.maxPowDvdDiv 2 y.natAbs).1 * oddPart y = y := by
  have hg : 1 < 2 ∧ y.natAbs ≠ 0 := ⟨by omega, by omega⟩
  have h : oddPartNat y.natAbs * 2^(Nat.maxPowDvdDiv 2 y.natAbs).1 = y.natAbs := by
    have := (Nat.maxPowDvdDiv.go_spec (n := y.natAbs) (p := 2) hg).1
    simpa [oddPartNat, Nat.divMaxPow, Nat.maxPowDvdDiv, hg] using this
  have h' := congrArg (fun n : Nat => (n : Int)) h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_of_nonneg hy.le] at h'
  rw [oddPart, Int.sign_eq_one_of_pos hy, one_mul, mul_comm]
  exact h'

/-- The general positive-odd return formula, for every branch. -/
theorem B_branch (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    1 ≤ stepK x ∧ 1 ≤ stepL x ∧
    2^(stepK x + stepL x) * B x = 9 * x + (2^(stepK x) - 1) := by
  have hy : 0 < 9*x-1 := by omega
  have e1 := two_pow_mul_oddPart (9*x-1) hy
  obtain ⟨ho, hp, _⟩ := oddPart_sign (9*x-1) (by omega)
  have hm := hp hy
  have e2 := two_pow_mul_oddPart (oddPart (9*x-1) + 1) (by omega)
  change 2^(stepK x) * oddPart (9*x-1) = 9*x-1 at e1
  change 2^(stepL x) * oddPart (oddPart (9*x-1) + 1)
    = oddPart (9*x-1) + 1 at e2
  set m := oddPart (9*x-1) with hmdef
  have hk : 1 ≤ stepK x := by
    rcases Nat.eq_zero_or_pos (stepK x) with h | h
    · rw [h, pow_zero, one_mul] at e1; omega
    · exact h
  have hl : 1 ≤ stepL x := by
    rcases Nat.eq_zero_or_pos (stepL x) with h | h
    · rw [h, pow_zero, one_mul] at e2
      obtain ⟨o, _, _⟩ := oddPart_sign (m+1) (by omega)
      omega
    · exact h
  have hT : T x = -((9*x-1)/2) := by rw [T_pos_odd x hx hodd]; omega
  have hA : A x = -m := by
    have h2 : oddPart (9*x-1) = oddPart ((9*x-1)/2) := by
      conv_lhs => rw [show 9*x-1 = 2 * ((9*x-1)/2) by omega]
      exact oddPart_two_mul _
    rw [A, hT, hmdef, h2]
    simp [oddPart, Int.sign_neg, Int.natAbs_neg]
  have hB : B x = oddPart (m+1) := by
    rw [B, hA, A, T_neg_odd _ (by omega) (by omega), sub_neg_eq_add, add_comm 1 m]
    conv_rhs => rw [show m+1 = 2 * ((m+1)/2) by omega]
    exact (oddPart_two_mul _).symm
  refine ⟨hk, hl, ?_⟩
  rw [hB, pow_add]
  linear_combination (2 : Int)^(stepK x) * e2 + e1

/-- Exponents `d_j = k_j + l_j` along the `B` orbit of `x`. -/
def orbitD (x : Int) (j : Nat) : Nat := stepK (B^[j] x) + stepL (B^[j] x)

/-- Constants `c_j = 2^k_j - 1` along the `B` orbit of `x`. -/
def orbitC (x : Int) (j : Nat) : Int := 2^(stepK (B^[j] x)) - 1

theorem orbit_recurrence (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (j : Nat) :
    2^(orbitD x j) * B^[j+1] x = 9 * B^[j] x + orbitC x j := by
  have p := iterate_preserves_pos_odd j x hx hodd
  rw [Function.iterate_succ_apply']
  exact (B_branch _ p.1 p.2).2.2

theorem orbitC_pos (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (j : Nat) :
    0 < orbitC x j := by
  have p := iterate_preserves_pos_odd j x hx hodd
  have hk := (B_branch _ p.1 p.2).1
  have : (2 : Int)^1 ≤ 2^(stepK (B^[j] x)) := pow_le_pow_right₀ (by norm_num) hk
  unfold orbitC
  omega

theorem all_branch_iterate_identity (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (n : Nat) :
    2^(sumD (orbitD x) n) * B^[n] x = 9^n * x + sumC (orbitD x) (orbitC x) n :=
  iterate_identity (fun j => B^[j] x) _ _ n
    (fun j _ => orbit_recurrence x hx hodd j)

theorem cycle_identity (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (n : Nat)
    (hc : B^[n] x = x) :
    (2^(sumD (orbitD x) n) - 9^n) * x = sumC (orbitD x) (orbitC x) n := by
  have h := all_branch_iterate_identity x hx hodd n
  rw [hc] at h
  linear_combination h

theorem positive_cycle_valuation (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (n : Nat)
    (hn : 0 < n) (hc : B^[n] x = x) :
    (9 : Int)^n < 2^(sumD (orbitD x) n) := by
  have h := cycle_identity x hx hodd n hc
  have hC : 0 < sumC (orbitD x) (orbitC x) n := by
    refine Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.2 hn⟩
    have := orbitC_pos x hx hodd j
    positivity
  rw [← h] at hC
  have := pos_of_mul_pos_left hC hx.le
  omega

theorem orbit_crossing_minimum_bound (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (r : Nat)
    (hmin : x ≤ B^[r] x) :
    (2^(sumD (orbitD x) r) - 9^r) * x ≤ sumC (orbitD x) (orbitC x) r :=
  crossing_minimum_bound (fun j => B^[j] x) _ _ r
    (fun j _ => orbit_recurrence x hx hodd j) hmin

end FluxionalInversion
