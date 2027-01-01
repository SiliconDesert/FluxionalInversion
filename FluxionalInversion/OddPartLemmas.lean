import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas
import FluxionalInversion.ReturnMap

namespace FluxionalInversion

private theorem odd_unique : ∀ (i j a b : Nat), a % 2 = 1 → b % 2 = 1 →
    a * 2^i = b * 2^j → a = b := by
  intro i
  induction i with
  | zero =>
    intro j a b ha hb h
    cases j with
    | zero => simpa using h
    | succ j =>
      rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
      omega
  | succ i ih =>
    intro j a b ha hb h
    cases j with
    | zero =>
      rw [pow_zero, mul_one, pow_succ, ← mul_assoc] at h
      omega
    | succ j =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      exact ih j a b ha hb (by omega)

private theorem dmp_spec (n : Nat) (hn : n ≠ 0) :
    (n.divMaxPow 2) * 2^(Nat.maxPowDvdDiv 2 n).1 = n ∧ (n.divMaxPow 2) % 2 = 1 := by
  have hg : 1 < 2 ∧ n ≠ 0 := ⟨by omega, hn⟩
  have h1 : (n.divMaxPow 2) * 2^(Nat.maxPowDvdDiv 2 n).1 = n := by
    have := (Nat.maxPowDvdDiv.go_spec (n := n) (p := 2) hg).1
    simpa [Nat.divMaxPow, Nat.maxPowDvdDiv, hg] using this
  have h2 := Nat.not_dvd_divMaxPow (p := 2) (by omega) hn
  exact ⟨h1, by omega⟩

private theorem dmp_eq (n q k : Nat) (hq : q % 2 = 1) (h : n = q * 2^k) :
    n.divMaxPow 2 = q := by
  have hn : n ≠ 0 := by
    rw [h]; exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))
  obtain ⟨h1, h2⟩ := dmp_spec n hn
  exact odd_unique _ k _ q h2 hq (h1.trans h)

private theorem dmp_two_mul (n : Nat) : (2 * n).divMaxPow 2 = n.divMaxPow 2 := by
  by_cases hn : n = 0
  · subst hn; rfl
  obtain ⟨h1, h2⟩ := dmp_spec n hn
  refine dmp_eq _ _ ((Nat.maxPowDvdDiv 2 n).1 + 1) h2 ?_
  rw [pow_succ, ← mul_assoc, h1, mul_comm]

theorem oddPartNat_spec (n : Nat) (hn : n ≠ 0) :
    ∃ k : Nat, n = 2^k * oddPartNat n ∧ oddPartNat n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 1
    · refine ⟨0, ?_, ?_⟩
      · have : oddPartNat n = n := by
          unfold oddPartNat
          exact dmp_eq _ _ 0 (by omega) (by simp)
        simp [this]
      · have : oddPartNat n = n := by
          unfold oddPartNat
          exact dmp_eq _ _ 0 (by omega) (by simp)
        omega
    · have h2 : n = 2 * (n / 2) := by omega
      have hstep : oddPartNat n = oddPartNat (n / 2) := by
        unfold oddPartNat
        conv_lhs => rw [h2]
        exact dmp_two_mul _
      obtain ⟨k, hk, ho⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, by rw [hstep]; exact ho⟩
      rw [hstep, pow_succ]
      calc n = 2 * (n / 2) := h2
        _ = 2 * (2^k * oddPartNat (n / 2)) := by rw [← hk]
        _ = 2^k * 2 * oddPartNat (n / 2) := by ring

theorem oddPartNat_eq_of_eq_two_pow_mul
    (n q : Nat) (k : Nat)
    (hqpos : 0 < q)
    (hqodd : q % 2 = 1)
    (hn : n = 2^k * q) :
    oddPartNat n = q := by
  subst hn
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    unfold oddPartNat
    exact dmp_eq _ _ 0 (by omega) (by simp)
  | succ k ih =>
    have e : 2^(k+1) * q = 2 * (2^k * q) := by rw [pow_succ]; ring
    have hne : 2^k * q ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
    rw [e]
    unfold oddPartNat at ih ⊢
    rw [dmp_two_mul]
    exact ih

/-- Positive signed lift of the natural stripping lemma. -/
theorem oddPart_eq_of_pos_two_pow_mul
    (x : Int) (q k : Nat)
    (hx : 0 < x)
    (hqpos : 0 < q)
    (hqodd : q % 2 = 1)
    (hxq : x = (2^k * q : Nat)) :
    oddPart x = q := by
  have h : x.natAbs = 2^k * q := by rw [hxq]; exact Int.natAbs_natCast _
  rw [oddPart, Int.sign_eq_one_of_pos hx,
    oddPartNat_eq_of_eq_two_pow_mul x.natAbs q k hqpos hqodd h, one_mul]

theorem oddPart_of_odd (x : Int) (h : x % 2 = 1) : oddPart x = x := by
  have hn : oddPartNat x.natAbs = x.natAbs := by
    unfold oddPartNat
    exact dmp_eq _ _ 0 (by omega) (by simp)
  rw [oddPart, hn]
  exact Int.sign_mul_natAbs x

theorem oddPart_two_mul (x : Int) : oddPart (2 * x) = oddPart x := by
  have hn : oddPartNat (2 * x).natAbs = oddPartNat x.natAbs := by
    unfold oddPartNat
    rw [Int.natAbs_mul]
    exact dmp_two_mul _
  rw [oddPart, oddPart, hn, Int.sign_mul, show Int.sign 2 = 1 from rfl, one_mul]

theorem oddPart_sign (x : Int) (hx : x ≠ 0) :
    oddPart x % 2 = 1 ∧ (0 < x → 0 < oddPart x) ∧ (x < 0 → oddPart x < 0) := by
  obtain ⟨_, _, ho⟩ := oddPartNat_spec x.natAbs (by omega)
  unfold oddPart
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    omega
  · rw [Int.sign_eq_one_of_pos h]
    omega

end FluxionalInversion
