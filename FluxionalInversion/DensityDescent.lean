
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import FluxionalInversion.Cylinder

namespace FluxionalInversion

theorem sqrt2_lower :
    (140 : ℝ) / 99 < Real.sqrt 2 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : (Real.sqrt 2)^2 = 2 := by norm_num
  nlinarith

theorem sqrt3_lower :
    (168 : ℝ) / 97 < Real.sqrt 3 := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs : (Real.sqrt 3)^2 = 3 := by norm_num
  nlinarith

theorem sqrt29_upper :
    Real.sqrt 29 < (517 : ℝ) / 96 := by
  have h0 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg 29
  have hs : (Real.sqrt 29)^2 = 29 := by norm_num
  nlinarith

theorem sqrt31_upper :
    Real.sqrt 31 < (451 : ℝ) / 81 := by
  have h0 : 0 ≤ Real.sqrt 31 := Real.sqrt_nonneg 31
  have hs : (Real.sqrt 31)^2 = 31 := by norm_num
  nlinarith

theorem sqrt35_upper :
    Real.sqrt 35 < (71 : ℝ) / 12 := by
  have h0 : 0 ≤ Real.sqrt 35 := Real.sqrt_nonneg 35
  have hs : (Real.sqrt 35)^2 = 35 := by norm_num
  nlinarith

end FluxionalInversion

namespace FluxionalInversion

/-- Elementary concavity bound used to control the large-k tail. -/
theorem sqrt_one_add_le
    (u : ℝ) (hu : 0 ≤ u) :
    Real.sqrt (1 + u) ≤ 1 + u / 2 := by
  have hleft : 0 ≤ Real.sqrt (1 + u) := Real.sqrt_nonneg _
  have hright : 0 ≤ 1 + u / 2 := by positivity
  have hs :
      (Real.sqrt (1 + u))^2 = 1 + u := by
    rw [Real.sq_sqrt]
    linarith
  nlinarith [sq_nonneg (u / 2)]

end FluxionalInversion

namespace FluxionalInversion

theorem hasSum_half_pow_from_four :
    HasSum
      (fun n : Nat => (2 : ℝ)^(-(n + 4 : Int)))
      (1 / 8 : ℝ) := by
  have h :
      HasSum (fun n : Nat => (1 / 2 : ℝ)^n) 2 := by
    convert
      hasSum_geometric_of_lt_one
        (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) using 1 <;>
      norm_num
  have h' := h.mul_left (1 / 16 : ℝ)
  convert h' using 1
  · ext n
    rw [show -(n + 4 : Int) = -(n : Int) - 4 by omega]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [zpow_neg]
    rw [← inv_pow]
    ring
  · norm_num

theorem hasSum_quarter_pow_from_four :
    HasSum
      (fun n : Nat => (4 : ℝ)^(-(n + 4 : Int)))
      (1 / 192 : ℝ) := by
  have h :
      HasSum (fun n : Nat => (1 / 4 : ℝ)^n) (4 / 3 : ℝ) := by
    convert
      hasSum_geometric_of_lt_one
        (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) using 1 <;>
      norm_num
  have h' := h.mul_left (1 / 256 : ℝ)
  convert h' using 1
  · ext n
    rw [show -(n + 4 : Int) = -(n : Int) - 4 by omega]
    rw [zpow_sub₀ (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num [zpow_neg]
    rw [← inv_pow]
    ring
  · norm_num

end FluxionalInversion

namespace FluxionalInversion

/-- The k-part of the square-root moment. -/
noncomputable def momentK (k : Nat) : ℝ :=
  Real.sqrt (27 + (2 : ℝ)^k) /
    ((2 : ℝ)^k * Real.sqrt ((2 : ℝ)^k))

/-- Elementary geometric majorant for the large-k tail. -/
theorem momentK_tail_bound
    (k : Nat) (hk : 4 ≤ k) :
    momentK k ≤
      (2 : ℝ)^(-(k : Int)) +
        (27 / 2 : ℝ) * (4 : ℝ)^(-(k : Int)) := by

  have hp : 0 < (2 : ℝ)^k := by positivity
  have hspos : 0 < Real.sqrt ((2 : ℝ)^k) :=
    Real.sqrt_pos.2 hp

  have hrewrite :
      Real.sqrt (27 + (2 : ℝ)^k)
        =
      Real.sqrt ((2 : ℝ)^k) *
        Real.sqrt (1 + 27 / (2 : ℝ)^k) := by
    rw [← Real.sqrt_mul (le_of_lt hp)]
    congr 1
    field_simp
    ring

  have hu : 0 ≤ 27 / (2 : ℝ)^k := by positivity

  have hconc :=
    sqrt_one_add_le (27 / (2 : ℝ)^k) hu

  rw [momentK, hrewrite]

  have hcancel :
      (Real.sqrt ((2 : ℝ)^k) *
          Real.sqrt (1 + 27 / (2 : ℝ)^k)) /
          ((2 : ℝ)^k * Real.sqrt ((2 : ℝ)^k))
        =
      Real.sqrt (1 + 27 / (2 : ℝ)^k) /
          (2 : ℝ)^k := by
    field_simp

  rw [hcancel]

  have hdiv :
      Real.sqrt (1 + 27 / (2 : ℝ)^k) /
          (2 : ℝ)^k
        ≤
      (1 + (27 / (2 : ℝ)^k) / 2) /
          (2 : ℝ)^k := by
    exact div_le_div_of_nonneg_right hconc (le_of_lt hp)

  calc
    Real.sqrt (1 + 27 / (2 : ℝ)^k) /
          (2 : ℝ)^k
        ≤
      (1 + (27 / (2 : ℝ)^k) / 2) /
          (2 : ℝ)^k := hdiv
    _ =
      (2 : ℝ)^(-(k : Int)) +
        (27 / 2 : ℝ) * (4 : ℝ)^(-(k : Int)) := by
      rw [zpow_neg, zpow_neg]
      norm_num [div_eq_mul_inv]
      rw [show ((2 : ℝ)^k)⁻¹ = (1 / 2 : ℝ)^k by
        rw [div_pow]
        norm_num]
      rw [show ((4 : ℝ)^k)⁻¹ = (1 / 4 : ℝ)^k by
        rw [div_pow]
        norm_num]
      have hbase :
          (1 / 4 : ℝ) = (1 / 2 : ℝ)^2 := by
        norm_num
      have hpow :
          ((1 / 2 : ℝ)^k)^2 = (1 / 4 : ℝ)^k := by
        rw [hbase, ← pow_mul, ← pow_mul]
        congr 1
        omega
      calc
        (1 + 27 * (1 / 2 : ℝ)^k * (1 / 2)) *
              (1 / 2 : ℝ)^k
            =
          (1 / 2 : ℝ)^k +
            (27 / 2) * (((1 / 2 : ℝ)^k)^2) := by
              ring
        _ =
          (1 / 2 : ℝ)^k +
            (27 / 2) * (1 / 4 : ℝ)^k := by
              rw [hpow]

end FluxionalInversion

namespace FluxionalInversion

theorem momentK_tail_summable :
    Summable (fun n : Nat => momentK (n + 4)) := by
  have hmaj :
      Summable
        (fun n : Nat =>
          (2 : ℝ)^(-(n + 4 : Int)) +
            (27 / 2 : ℝ) *
              (4 : ℝ)^(-(n + 4 : Int))) := by
    exact
      hasSum_half_pow_from_four.summable.add
        (hasSum_quarter_pow_from_four.summable.mul_left (27 / 2 : ℝ))

  apply Summable.of_nonneg_of_le
    (fun n => by
      unfold momentK
      positivity)
    (fun n => momentK_tail_bound (n + 4) (by omega))
    hmaj

theorem momentK_tail_tsum_le :
    ∑' n : Nat, momentK (n + 4) ≤ (25 / 128 : ℝ) := by

  have hright :
      HasSum
        (fun n : Nat =>
          (2 : ℝ)^(-(n + 4 : Int)) +
            (27 / 2 : ℝ) *
              (4 : ℝ)^(-(n + 4 : Int)))
        (25 / 128 : ℝ) := by
    have h :=
      hasSum_half_pow_from_four.add
        (hasSum_quarter_pow_from_four.mul_left (27 / 2 : ℝ))
    convert h using 1 <;> norm_num

  have hle :=
    momentK_tail_summable.tsum_le_tsum
      (fun n =>
        momentK_tail_bound (n + 4) (by omega))
      hright.summable

  have htsum :
      (∑' i : Nat,
        ((2 : ℝ)^(-(i + 4 : Int)) +
          (27 / 2 : ℝ) *
            (4 : ℝ)^(-(i + 4 : Int))))
        = (25 / 128 : ℝ) := by
    exact hright.tsum_eq

  calc
    (∑' n : Nat, momentK (n + 4))
        ≤
      ∑' i : Nat,
        ((2 : ℝ)^(-(i + 4 : Int)) +
          (27 / 2 : ℝ) *
            (4 : ℝ)^(-(i + 4 : Int))) := hle
    _ = (25 / 128 : ℝ) := htsum

end FluxionalInversion

namespace FluxionalInversion

theorem momentK_one_bound :
    momentK 1 < (17061 / 8960 : ℝ) := by
  unfold momentK
  norm_num
  have h2 := sqrt2_lower
  have h29 := sqrt29_upper
  have hs2 : Real.sqrt 2 > 0 := Real.sqrt_pos.2 (by norm_num)
  have hden : 0 < 2 * Real.sqrt 2 := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith

theorem momentK_two_bound :
    momentK 2 < (451 / 648 : ℝ) := by
  unfold momentK
  norm_num
  have h31 := sqrt31_upper
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num]
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  rw [hs4]
  nlinarith

theorem momentK_three_bound :
    momentK 3 < (2343 / 8960 : ℝ) := by
  unfold momentK
  norm_num
  have h2 := sqrt2_lower
  have h35 := sqrt35_upper
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num]
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  have hs8 :
      Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hs4]
  rw [hs8]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hnorm :
      8 * (2 * Real.sqrt 2) = 16 * Real.sqrt 2 := by ring
  rw [hnorm]
  have hden : 0 < 16 * Real.sqrt 2 := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith

end FluxionalInversion

namespace FluxionalInversion

theorem momentK_summable :
    Summable (fun k : Nat => momentK (k + 1)) := by
  have htail :
      Summable (fun n : Nat => momentK (n + 4)) :=
    momentK_tail_summable

  have hshift :
      Summable (fun n : Nat => momentK (n + 3 + 1)) := by
    simpa [Nat.add_assoc] using htail

  exact
    (summable_nat_add_iff 3).mp hshift

theorem momentK_tsum_lt :
    (∑' k : Nat, momentK (k + 1))
      < (158471 / 51840 : ℝ) := by

  have hsplit :=
    momentK_summable.sum_add_tsum_nat_add 3

  have htail :
      (∑' n : Nat, momentK (n + 4))
        ≤ (25 / 128 : ℝ) :=
    momentK_tail_tsum_le

  have h1 := momentK_one_bound
  have h2 := momentK_two_bound
  have h3 := momentK_three_bound

  have hhead :
      momentK 1 + momentK 2 + momentK 3
        <
      (17061 / 8960 : ℝ) +
      (451 / 648 : ℝ) +
      (2343 / 8960 : ℝ) := by
    linarith

  have hsplit' :
      (∑' k : Nat, momentK (k + 1))
        =
      momentK 1 + momentK 2 + momentK 3 +
        ∑' n : Nat, momentK (n + 4) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at hsplit
    norm_num at hsplit
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsplit.symm

  rw [hsplit']
  norm_num at hhead htail ⊢
  linarith


end FluxionalInversion

namespace FluxionalInversion

theorem ell_factor_bound :
    1 / (2 * Real.sqrt 2 - 1) < (99 / 181 : ℝ) := by
  have h2 := sqrt2_lower
  have hden : 0 < 2 * Real.sqrt 2 - 1 := by
    nlinarith
  apply (div_lt_iff₀ hden).2
  nlinarith

theorem inv_sqrt3_bound :
    1 / Real.sqrt 3 < (97 / 168 : ℝ) := by
  have h3 := sqrt3_lower
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  apply (div_lt_iff₀ hs3).2
  nlinarith

/--
Rational contraction constant assembled from the certified k-sum,
the l-geometric factor, and the `1/sqrt 3` normalization.
-/
theorem square_root_moment_rational_bound :
    (158471 / 51840 : ℝ) *
        (99 / 181 : ℝ) *
        (97 / 168 : ℝ)
      < (97 / 100 : ℝ) := by
  norm_num

end FluxionalInversion
