import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import FluxionalInversion.CycleCap

namespace FluxionalInversion

/-- Product of the exact-pair weights `27 + 2^k_j` along the first `n` steps. -/
def refProd (x : Int) (n : Nat) : Int :=
  ∏ j ∈ Finset.range n, (27 + 2^(stepK (B^[j] x)))

theorem refProd_succ (x : Int) (n : Nat) :
    refProd x (n+1) = refProd x n * (27 + 2^(stepK (B^[n] x))) :=
  Finset.prod_range_succ _ _

/-- One-step bound retaining `k` and `l` separately (for `x ≥ 3`). -/
theorem refined_step (x : Int) (hx : 3 ≤ x) (hodd : x % 2 = 1) :
    3 * 2^(stepK x + stepL x) * B x < (27 + 2^(stepK x)) * x := by
  obtain ⟨hk, _, h⟩ := B_branch x (by omega) hodd
  have hQ : (2 : Int) ≤ 2^(stepK x) := by
    have := pow_le_pow_right₀ (show (1 : Int) ≤ 2 by norm_num) hk; simpa using this
  rw [mul_assoc, h]
  generalize (2 : Int)^(stepK x) = Q at *
  nlinarith [mul_nonneg (show (0 : Int) ≤ x - 3 by omega) (show (0 : Int) ≤ Q by omega)]

private theorem prod_succ_step (x : Int) (n : Nat) (hodd : x % 2 = 1) (hx : 3 ≤ x)
    (hn : 3 ≤ B^[n] x)
    (ih : 3^n * 2^(sumD (orbitD x) n) * B^[n] x ≤ refProd x n * x) :
    3^(n+1) * 2^(sumD (orbitD x) (n+1)) * B^[n+1] x < refProd x (n+1) * x := by
  have p := iterate_preserves_pos_odd n x (by omega) hodd
  have st := refined_step _ hn p.2
  have e : sumD (orbitD x) (n+1) =
      sumD (orbitD x) n + (stepK (B^[n] x) + stepL (B^[n] x)) :=
    Finset.sum_range_succ _ _
  rw [e, refProd_succ, Function.iterate_succ_apply']
  have hP : (0 : Int) < 3^n * 2^(sumD (orbitD x) n) := by positivity
  have h1 : (3 : Int)^(n+1) * 2^(sumD (orbitD x) n + (stepK (B^[n] x) + stepL (B^[n] x)))
        * B (B^[n] x)
      = (3^n * 2^(sumD (orbitD x) n)) *
        (3 * 2^(stepK (B^[n] x) + stepL (B^[n] x)) * B (B^[n] x)) := by ring
  rw [h1]
  have h2 := mul_lt_mul_of_pos_left st hP
  have h3 : (27 + 2^(stepK (B^[n] x))) * (3^n * 2^(sumD (orbitD x) n) * B^[n] x)
      ≤ (27 + 2^(stepK (B^[n] x))) * (refProd x n * x) :=
    mul_le_mul_of_nonneg_left ih (by positivity)
  nlinarith [h2, h3]

theorem refined_prod_bound (x : Int) (hx : 3 ≤ x) (hodd : x % 2 = 1) (n : Nat)
    (h3 : ∀ j, j < n → 3 ≤ B^[j] x) :
    3^n * 2^(sumD (orbitD x) n) * B^[n] x ≤ refProd x n * x := by
  induction n with
  | zero => simp [sumD, refProd]
  | succ n ih =>
    exact (prod_succ_step x n hodd hx (h3 n (by omega))
      (ih fun j hj => h3 j (by omega))).le

theorem refined_prod_strict (x : Int) (hx : 3 ≤ x) (hodd : x % 2 = 1) (n : Nat)
    (hn : 0 < n) (h3 : ∀ j, j < n → 3 ≤ B^[j] x) :
    3^n * 2^(sumD (orbitD x) n) * B^[n] x < refProd x n * x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact prod_succ_step x m hodd hx (h3 m (by omega))
    (refined_prod_bound x hx hodd m fun j hj => h3 j (by omega))

private theorem B_one : B 1 = 1 := by
  have g := B_growth_bound 1 (by norm_num) (by norm_num)
  have p := B_preserves_pos_odd 1 (by norm_num) (by norm_num)
  omega

/-- Refined descent certificate: the `(k,l)`-weight product at most `3^n 2^{D_n}`
forces `B^n x < x`. -/
theorem refined_descent (x : Int) (hx : 3 ≤ x) (hodd : x % 2 = 1) (n : Nat) (hn : 0 < n)
    (h : refProd x n ≤ 3^n * 2^(sumD (orbitD x) n)) : B^[n] x < x := by
  by_cases h3 : ∀ j, j < n → 3 ≤ B^[j] x
  · have s := refined_prod_strict x hx hodd n hn h3
    have hpos : (0 : Int) < 3^n * 2^(sumD (orbitD x) n) := by positivity
    have h4 : refProd x n * x ≤ (3^n * 2^(sumD (orbitD x) n)) * x :=
      mul_le_mul_of_nonneg_right h (by omega)
    exact lt_of_mul_lt_mul_left (by linarith) hpos.le
  · push_neg at h3
    obtain ⟨j, hj, hlt⟩ := h3
    have p := iterate_preserves_pos_odd j x (by omega) hodd
    have h1 : B^[j] x = 1 := by omega
    have : B^[n] x = 1 := by
      rw [show n = (n - j) + j by omega, Function.iterate_add_apply, h1]
      exact Function.iterate_fixed B_one _
    omega

/-- Any FDC counterexample above 3 satisfies `3^n 2^{D_n} < refProd` for all `n > 0`. -/
theorem refined_frequency_bound (x : Int) (hx : 3 ≤ x) (hodd : x % 2 = 1)
    (hnd : ∀ n, x ≤ B^[n] x) (n : Nat) (hn : 0 < n) :
    3^n * 2^(sumD (orbitD x) n) < refProd x n := by
  by_contra hc
  have := refined_descent x hx hodd n hn (not_lt.1 hc)
  have := hnd n
  omega

end FluxionalInversion
