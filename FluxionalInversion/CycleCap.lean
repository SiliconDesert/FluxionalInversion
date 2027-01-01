import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import FluxionalInversion.Dichotomy

namespace FluxionalInversion

/-- Universal growth bound: `B x < (11/4) x`. -/
theorem B_growth_bound (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    4 * B x < 11 * x := by
  obtain ⟨hk, hl, h⟩ := B_branch x hx hodd
  have hQ : (2 : Int) ≤ 2^(stepK x) := by
    have := pow_le_pow_right₀ (show (1 : Int) ≤ 2 by norm_num) hk; simpa using this
  have hR : (2 : Int) ≤ 2^(stepL x) := by
    have := pow_le_pow_right₀ (show (1 : Int) ≤ 2 by norm_num) hl; simpa using this
  rw [pow_add] at h
  generalize (2 : Int)^(stepK x) = Q at *
  generalize (2 : Int)^(stepL x) = R at *
  generalize B x = b at *
  by_contra hc
  push_neg at hc
  have e1 : 0 ≤ (R - 2) * (x * Q) := mul_nonneg (by linarith) (mul_nonneg hx.le (by linarith))
  have e2 : 0 ≤ (Q - 2) * (22 * x - 4) := mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ (4 * b - 11 * x) * (Q * R) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  nlinarith [e1, e2, e3, h]

/-- In a cycle whose start `x` is minimal, `4^j * B^j x ≤ 11^j * x`. -/
theorem iterate_growth (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (j : Nat) :
    4^j * B^[j] x ≤ 11^j * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have p := iterate_preserves_pos_odd j x hx hodd
    have g := B_growth_bound _ p.1 p.2
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have : (0 : Int) < 4^j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left g.le this.le]

theorem cycle_max_le (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (n : Nat) (hn : 0 < n)
    (hc : B^[n] x = x) (j : Nat) :
    4^(n-1) * B^[j] x ≤ 11^(n-1) * x := by
  have hper : Function.IsPeriodicPt B n x := hc
  rw [← hper.iterate_mod_apply j]
  have hlt : j % n < n := Nat.mod_lt _ hn
  have h1 := iterate_growth x hx hodd (j % n)
  have h4 : (4 : Int)^(n-1) = 4^(j % n) * 4^(n-1-j % n) := by
    rw [← pow_add]; congr 1; omega
  have h11 : (11 : Int)^(j % n) * 11^(n-1-j % n) = 11^(n-1) := by
    rw [← pow_add]; congr 1; omega
  have hle : (4 : Int)^(n-1-j % n) ≤ 11^(n-1-j % n) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos : (0 : Int) < 4^(n-1-j % n) := by positivity
  rw [h4, mul_assoc, ← h11]
  calc (4 : Int)^(j % n) * (4^(n-1-j % n) * B^[j % n] x)
      = 4^(n-1-j % n) * (4^(j % n) * B^[j % n] x) := by ring
    _ ≤ 4^(n-1-j % n) * (11^(j % n) * x) := mul_le_mul_of_nonneg_left h1 hpos.le
    _ ≤ 11^(n-1-j % n) * (11^(j % n) * x) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 11^(j % n) * 11^(n-1-j % n) * x := by ring

theorem cycle_exponent_bound (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (n : Nat) (hn : 0 < n)
    (hc : B^[n] x = x) (hmin : ∀ j, x ≤ B^[j] x) (j : Nat) :
    (4 : Int)^(n-1) * 2^(orbitD x j - 1) < 9 * 11^(n-1) := by
  have p := iterate_preserves_pos_odd j x hx hodd
  obtain ⟨hk, hl, h⟩ := B_branch _ p.1 p.2
  have hrec : 2^(orbitD x j) * B^[j+1] x = 9 * B^[j] x + orbitC x j :=
    orbit_recurrence x hx hodd j
  have hdk : stepK (B^[j] x) ≤ orbitD x j - 1 := by unfold orbitD; omega
  have hd1 : 1 ≤ orbitD x j := by unfold orbitD; omega
  have hH : (2 : Int)^(orbitD x j) = 2 * 2^(orbitD x j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hc2 : orbitC x j ≤ 2^(orbitD x j - 1) - 1 := by
    unfold orbitC
    have := pow_le_pow_right₀ (show (1 : Int) ≤ 2 by norm_num) hdk
    linarith
  set H : Int := 2^(orbitD x j - 1) with hHdef
  set x' := B^[j+1] x
  set y := B^[j] x
  have hx' : x ≤ x' := hmin _
  have h1 : H * (2 * x' - 1) < 9 * y := by rw [hH] at hrec; nlinarith
  have hy := cycle_max_le x hx hodd n hn hc j
  have ha : (0 : Int) < 4^(n-1) := by positivity
  have hb : (0 : Int) < 11^(n-1) := by positivity
  have hHp : 0 < H := by positivity
  have hpos : 0 < 2 * x' - 1 := by linarith
  have key : (2 * x' - 1) * (4^(n-1) * H) < (2 * x' - 1) * (9 * 11^(n-1)) := by
    have e1 := mul_lt_mul_of_pos_left h1 ha
    have e2 : (9 : Int) * (4^(n-1) * y) ≤ 9 * (11^(n-1) * x) := by linarith
    have e3 : (11 : Int)^(n-1) * x ≤ 11^(n-1) * (2 * x' - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    nlinarith
  have := lt_of_mul_lt_mul_left key hpos.le
  rw [hHdef] at this; linarith [this]

/-- For periods up to 10, every exponent is at most 17. -/
theorem cycle_exponent_le_17 (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (n : Nat)
    (hn : 0 < n) (hn10 : n ≤ 10)
    (hc : B^[n] x = x) (hmin : ∀ j, x ≤ B^[j] x) (j : Nat) :
    orbitD x j ≤ 17 := by
  have h := cycle_exponent_bound x hx hodd n hn hc hmin j
  have hd : 2 ≤ orbitD x j := by
    obtain ⟨hk, hl, _⟩ := B_branch _ (iterate_preserves_pos_odd j x hx hodd).1
      (iterate_preserves_pos_odd j x hx hodd).2
    unfold orbitD; omega
  by_contra hgt
  push_neg at hgt
  have h17 : (2 : Int)^17 ≤ 2^(orbitD x j - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h' : 4^(n-1) * (2 : Int)^17 < 9 * 11^(n-1) := by
    have := mul_le_mul_of_nonneg_left h17 (show (0 : Int) ≤ 4^(n-1) by positivity)
    linarith
  interval_cases n <;> norm_num at h'

end FluxionalInversion
