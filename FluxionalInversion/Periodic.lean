import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Padics.PadicIntegers
import FluxionalInversion.BranchWords

namespace FluxionalInversion

/-- Constant term of a branch: `2^d * x' = 9 * x + c`. -/
def Branch.c : Branch → Nat
  | .E => 1 | .F => 1 | .G => 3

/-- Power of two removed by a branch. -/
def Branch.d : Branch → Nat
  | .E => 2 | .F => 3 | .G => 3

/-- Total power of two over `n` letters of `w` starting at `s`. -/
def blockD (w : Nat → Branch) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blockD w s n + (w (s+n)).d

/-- Affine constant over `n` letters of `w` starting at `s`. -/
def blockC (w : Nat → Branch) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 9 * blockC w s n + (w (s+n)).c * 2^(blockD w s n)

theorem blockD_bounds (w : Nat → Branch) (s n : Nat) :
    2 * n ≤ blockD w s n ∧ blockD w s n ≤ 3 * n := by
  induction n with
  | zero => simp [blockD]
  | succ n ih =>
    have : 2 ≤ (w (s+n)).d ∧ (w (s+n)).d ≤ 3 := by
      cases w (s+n) <;> simp [Branch.d]
    simp only [blockD]; omega

theorem blockC_pos (w : Nat → Branch) (s n : Nat) (hn : 0 < n) : 0 < blockC w s n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 0 < (w (s+m)).c := by cases w (s+m) <;> simp [Branch.c]
  simp only [blockC]
  exact Nat.add_pos_right _ (Nat.mul_pos this (Nat.two_pow_pos _))

theorem block_identity (w : Nat → Branch) (z : Nat → ℤ_[2])
    (hz : ∀ n, 2^(w n).d * z (n+1) = 9 * z n + (w n).c) (s n : Nat) :
    2^(blockD w s n) * z (s+n) = 9^n * z s + (blockC w s n : ℤ_[2]) := by
  induction n with
  | zero => simp [blockD, blockC]
  | succ n ih =>
    simp only [blockD, blockC, pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← add_assoc s n 1]
    linear_combination (2 : ℤ_[2])^(blockD w s n) * hz (s+n) + 9 * ih

theorem block_periodic (w : Nat → Branch) (N p : Nat)
    (hper : ∀ n, N ≤ n → w (n+p) = w n) (m k : Nat) :
    blockD w (N + m*p) k = blockD w N k ∧ blockC w (N + m*p) k = blockC w N k := by
  have hw : ∀ m i, w (N + m*p + i) = w (N + i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro i
      rw [show N + (m+1)*p + i = (N + m*p + i) + p by ring,
        hper _ (by omega), ih]
  induction k with
  | zero => simp [blockD, blockC]
  | succ k ih => simp only [blockD, blockC, hw, ih.1, ih.2, and_self]

/-- A 2-adic integer divisible by arbitrarily large powers of two is zero. -/
theorem eq_zero_of_two_pow_dvd (y : ℤ_[2]) (h : ∀ m : Nat, (2 : ℤ_[2])^m ∣ y) :
    y = 0 := by
  by_contra hy
  have := (PadicInt.norm_le_pow_iff_mem_span_pow y (y.valuation + 1)).2
    (Ideal.mem_span_singleton.2 (by exact_mod_cast h _))
  rw [PadicInt.norm_le_pow_iff_le_valuation y hy] at this
  omega

/-- Every 2-adic point with an eventually periodic E/F/G code is a
negative rational number. -/
theorem eventually_periodic_code_negative_rational
    (w : Nat → Branch) (z : Nat → ℤ_[2])
    (hz : ∀ n, 2^(w n).d * z (n+1) = 9 * z n + (w n).c)
    (N p : Nat) (hp : 0 < p) (hper : ∀ n, N ≤ n → w (n+p) = w n) :
    ∃ q : ℚ, q < 0 ∧ (q : ℚ_[2]) = (z 0 : ℚ_[2]) := by
  set D := blockD w N p with hD
  set C := blockC w N p with hC
  have hDb := blockD_bounds w N p
  have hlt : 2^D < 9^p :=
    calc 2^D ≤ 2^(3*p) := Nat.pow_le_pow_right (by omega) hDb.2
      _ = 8^p := by rw [pow_mul]; norm_num
      _ < 9^p := Nat.pow_lt_pow_left (by omega) (by omega)
  set M : Nat := 9^p - 2^D with hM
  have hMpos : 0 < M := by omega
  have hMc : (M : ℤ_[2]) = 9^p - 2^D := by
    rw [hM, Nat.cast_sub hlt.le]; push_cast; ring
  let Y : Nat → ℤ_[2] := fun m => M * z (N + m*p) + C
  have step : ∀ m, 2^D * Y (m+1) = 9^p * Y m := by
    intro m
    have h := block_identity w z hz (N + m*p) p
    have per := block_periodic w N p hper m p
    rw [per.1, per.2, ← hD, ← hC,
      show N + m*p + p = N + (m+1)*p by ring] at h
    simp only [Y]
    linear_combination (M : ℤ_[2]) * h + (C : ℤ_[2]) * hMc
  have iter : ∀ m, 2^(D*m) * Y m = 9^(p*m) * Y 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show D*(m+1) = D*m + D by ring, show p*(m+1) = p*m + p by ring,
        pow_add, pow_add]
      linear_combination (2 : ℤ_[2])^(D*m) * step m + (9 : ℤ_[2])^p * ih
  have unit9 : IsUnit (9 : ℤ_[2]) := by
    have : ‖((9 : ℤ) : ℤ_[2])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
      rw [PadicInt.norm_int_lt_one_iff_dvd] at h
      omega
    exact PadicInt.isUnit_iff.2 (by exact_mod_cast this)
  have hY0 : Y 0 = 0 := by
    apply eq_zero_of_two_pow_dvd
    intro m
    have hm : m ≤ D * m := Nat.le_mul_of_pos_left _ (by omega)
    refine dvd_trans (pow_dvd_pow 2 hm) ?_
    refine (unit9.pow (p*m)).dvd_mul_left.1 ?_
    exact ⟨Y m, (iter m).symm⟩
  have hN : (M : ℚ_[2]) * (z N : ℚ_[2]) + C = 0 := by
    have := congrArg (fun a : ℤ_[2] => (a : ℚ_[2])) hY0
    simpa [Y] using this
  have hpre : (2 : ℚ_[2])^(blockD w 0 N) * (z N : ℚ_[2])
      = 9^N * (z 0 : ℚ_[2]) + (blockC w 0 N : ℚ_[2]) := by
    have := congrArg (fun a : ℤ_[2] => (a : ℚ_[2])) (block_identity w z hz 0 N)
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_pow,
      PadicInt.coe_natCast, zero_add] at this
    exact_mod_cast this
  refine ⟨(2^(blockD w 0 N) * (-(C : ℚ) / M) - blockC w 0 N) / 9^N, ?_, ?_⟩
  · have hCq : (0 : ℚ) < C := by exact_mod_cast blockC_pos w N p hp
    have hMq : (0 : ℚ) < M := by exact_mod_cast hMpos
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have h1 : -(C : ℚ) / M < 0 := div_neg_of_neg_of_pos (by linarith) hMq
    have h2 : (2 : ℚ)^(blockD w 0 N) * (-(C : ℚ) / M) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) h1
    have h3 : (0 : ℚ) ≤ blockC w 0 N := Nat.cast_nonneg _
    linarith
  · have hM0 : (M : ℚ_[2]) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hzN : (z N : ℚ_[2]) = -(C : ℚ_[2]) / M := by
      field_simp
      linear_combination hN
    have h9 : (9 : ℚ_[2])^N ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hzN] at hpre
    push_cast
    rw [div_eq_iff h9]
    linear_combination hpre

/-- No positive integer has an eventually periodic E/F/G itinerary under `B`. -/
theorem no_positive_eventually_periodic_itinerary
    (x : Int) (hx : 0 < x) (w : Nat → Branch)
    (N p : Nat) (hp : 0 < p) (hper : ∀ n, N ≤ n → w (n+p) = w n) :
    ¬ ∀ n, BranchHolds (w n) (Nat.iterate B n x) := by
  intro h
  have key : ∀ (b : Branch) (y : Int), 0 < y → BranchHolds b y →
      0 < B y ∧ 2^b.d * B y = 9 * y + b.c := by
    intro b y hy hb
    cases b <;> simp only [BranchHolds] at hb
    · rw [B_eq_E y hy hb]; unfold IsE at hb
      simp only [FluxionalInversion.E, Branch.c, Branch.d]; omega
    · rw [B_eq_F y hy hb]; unfold IsF at hb
      simp only [FluxionalInversion.F, Branch.c, Branch.d]; omega
    · rw [B_eq_G y hy hb]; unfold IsG at hb
      simp only [FluxionalInversion.G, Branch.c, Branch.d]; omega
  have hsucc : ∀ n, B^[n+1] x = B (B^[n] x) := fun n =>
    Function.iterate_succ_apply' B n x
  have hpos : ∀ n, 0 < B^[n] x := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [hsucc]; exact (key _ _ ih (h n)).1
  have hz : ∀ n, (2 : ℤ_[2])^(w n).d * ((B^[n+1] x : Int) : ℤ_[2])
      = 9 * ((B^[n] x : Int) : ℤ_[2]) + (w n).c := by
    intro n
    have := congrArg (fun a : Int => (a : ℤ_[2])) (key _ _ (hpos n) (h n)).2
    rw [hsucc]
    simpa using this
  obtain ⟨q, hq, e⟩ := eventually_periodic_code_negative_rational
    w (fun n => ((B^[n] x : Int) : ℤ_[2])) hz N p hp hper
  have e' : (q : ℚ_[2]) = ((x : ℚ) : ℚ_[2]) := by simpa using e
  have : q = (x : ℚ) := Rat.cast_injective e'
  have : (0 : ℚ) < x := by exact_mod_cast hx
  linarith

end FluxionalInversion
