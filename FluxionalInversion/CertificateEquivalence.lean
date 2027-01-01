import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import FluxionalInversion.RefinedDescent
import FluxionalInversion.FrequencyDescent

namespace FluxionalInversion

/-- Universal eventual firing of the refined v10 certificate. -/
def RefinedUniversalCertificate : Prop :=
  ∀ x : Int, 3 ≤ x → x % 2 = 1 →
    ∃ n : Nat, 0 < n ∧
      refProd x n ≤ 3^n * 2^(sumD (orbitD x) n)

/-- Elementary domination used after an orbit reaches the fixed point 1. -/
theorem thirtyfive_fortyeight_domination
    (A B : Nat) (hA : 0 < A) (hB : 0 < B) :
    ∃ m : Nat, A * 35^m ≤ B * 48^m := by
  have hratio : (35 : ℚ) / 48 < 1 := by norm_num
  have hx : 0 < (B : ℚ) / A := by positivity
  obtain ⟨m, hm⟩ :=
    exists_pow_lt_of_lt_one hx hratio
  use m
  rw [div_pow] at hm
  have hAq : 0 < (A : ℚ) := by positivity
  have h48q : 0 < (48 : ℚ)^m := by positivity
  have hmA :
      (A : ℚ) * (35^m / 48^m) < B := by
    calc
      (A : ℚ) * (35^m / 48^m)
          < A * ((B : ℚ) / A) :=
            mul_lt_mul_of_pos_left hm hAq
      _ = B := by
            field_simp
  have hm' :
      (A : ℚ) * 35^m < (B : ℚ) * 48^m := by
    apply (div_lt_iff₀ h48q).mp
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmA
  exact_mod_cast hm'.le

/-- Universal firing of the refined certificate implies FDC. -/
theorem refined_universal_certificate_implies_descent
    (h : RefinedUniversalCertificate) :
    FluxionalDescent := by
  intro x hx hodd
  have hx3 : 3 ≤ x := by
    have hp : x % 2 = 1 := hodd
    omega
  obtain ⟨n, hn, hcert⟩ := h x hx3 hodd
  exact ⟨n, refined_descent x hx3 hodd n hn hcert⟩

end FluxionalInversion

namespace FluxionalInversion

theorem B_one_eq : B 1 = 1 := by
  have g := B_growth_bound 1 (by norm_num) (by norm_num)
  have p := B_preserves_pos_odd 1 (by norm_num) (by norm_num)
  omega

theorem stepK_one : stepK 1 = 3 := by
  unfold stepK
  norm_num
  rw [show (8 : Nat) = 2^3 by norm_num]
  exact Nat.multiplicity_prime_pow 3

theorem stepL_one : stepL 1 = 1 := by
  obtain ⟨_, hl, h⟩ :=
    B_branch 1 (by norm_num) (by norm_num)
  rw [B_one_eq, stepK_one] at h
  norm_num at h
  have hlt : stepL 1 < 2 := by
    by_contra hc
    have hp :
        (2 : Int)^2 ≤ 2^(stepL 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hp' :
        (32 : Int) ≤ 2^(3 + stepL 1) := by
      rw [pow_add]
      norm_num
      nlinarith
    nlinarith
  omega

theorem orbitD_one (j : Nat) : orbitD 1 j = 4 := by
  unfold orbitD
  rw [Function.iterate_fixed B_one_eq]
  simp [stepK_one, stepL_one]

end FluxionalInversion

namespace FluxionalInversion

theorem refProd_one (m : Nat) :
    refProd 1 m = 35^m := by
  induction m with
  | zero =>
      simp [refProd]
  | succ m ih =>
      rw [refProd_succ, ih]
      rw [Function.iterate_fixed B_one_eq, stepK_one]
      norm_num
      ring

theorem sumD_orbitD_one (m : Nat) :
    sumD (orbitD 1) m = 4 * m := by
  unfold sumD
  simp [orbitD_one, Nat.mul_comm]

end FluxionalInversion

namespace FluxionalInversion

theorem iterate_after_reaches_one
    (x : Int) (N m : Nat)
    (hN : B^[N] x = 1) :
    B^[N + m] x = 1 := by
  rw [Nat.add_comm, Function.iterate_add_apply, hN]
  exact Function.iterate_fixed B_one_eq m

end FluxionalInversion

namespace FluxionalInversion

theorem refProd_after_reaches_one
    (x : Int) (N m : Nat)
    (hN : B^[N] x = 1) :
    refProd x (N + m) = refProd x N * 35^m := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Nat.add_succ, refProd_succ, ih]
      have hNm : B^[N + m] x = 1 :=
        iterate_after_reaches_one x N m hN
      rw [hNm, stepK_one]
      norm_num
      ring

end FluxionalInversion

namespace FluxionalInversion

theorem sumD_after_reaches_one
    (x : Int) (N m : Nat)
    (hN : B^[N] x = 1) :
    sumD (orbitD x) (N + m) =
      sumD (orbitD x) N + 4 * m := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Nat.add_succ]
      rw [sumD, Finset.sum_range_succ]
      rw [show (∑ j ∈ Finset.range (N + m), orbitD x j) =
          sumD (orbitD x) (N + m) by rfl]
      rw [ih]
      have hNm : B^[N + m] x = 1 :=
        iterate_after_reaches_one x N m hN
      unfold orbitD
      rw [hNm, stepK_one, stepL_one]
      omega

end FluxionalInversion

namespace FluxionalInversion

theorem refined_rhs_after_reaches_one
    (x : Int) (N m : Nat)
    (hN : B^[N] x = 1) :
    (3 : Int)^(N + m) * 2^(sumD (orbitD x) (N + m)) =
      (3^N * 2^(sumD (orbitD x) N)) * 48^m := by
  rw [sumD_after_reaches_one x N m hN]
  rw [pow_add, pow_add]
  have h16 : (2 : Int)^(4 * m) = 16^m := by
    calc
      (2 : Int)^(4 * m) = ((2 : Int)^4)^m := by
        rw [pow_mul]
      _ = 16^m := by norm_num
  rw [h16]
  rw [show (48 : Int)^m = 3^m * 16^m by
    rw [← mul_pow]
    norm_num]
  ring

end FluxionalInversion

namespace FluxionalInversion

theorem descent_implies_refined_universal_certificate
    (hFDC : FluxionalDescent) :
    RefinedUniversalCertificate := by
  intro x hx hodd

  obtain ⟨N, hN⟩ :=
    descent_implies_reduced_termination hFDC x (by omega) hodd

  have hA : 0 < refProd x N := by
    unfold refProd
    positivity

  have hB :
      0 < (3 : Int)^N * 2^(sumD (orbitD x) N) := by
    positivity

  have hAN : 0 < Int.natAbs (refProd x N) := by
    rw [Int.natAbs_pos]
    omega

  have hBN :
      0 < Int.natAbs ((3 : Int)^N * 2^(sumD (orbitD x) N)) := by
    rw [Int.natAbs_pos]
    omega

  obtain ⟨m, hm⟩ :=
    thirtyfive_fortyeight_domination
      (Int.natAbs (refProd x N))
      (Int.natAbs ((3 : Int)^N * 2^(sumD (orbitD x) N)))
      hAN hBN

  let n := N + m

  have hprod :
      refProd x n = refProd x N * 35^m := by
    exact refProd_after_reaches_one x N m hN

  have hrhs :
      (3 : Int)^n * 2^(sumD (orbitD x) n) =
        ((3 : Int)^N * 2^(sumD (orbitD x) N)) * 48^m := by
    exact refined_rhs_after_reaches_one x N m hN

  have hmInt :
      refProd x N * (35 : Int)^m ≤
        ((3 : Int)^N * 2^(sumD (orbitD x) N)) * 48^m := by
    have hmCast :
        (Int.natAbs (refProd x N) : Int) * (35 : Int)^m ≤
          (Int.natAbs ((3 : Int)^N * 2^(sumD (orbitD x) N)) : Int) *
            (48 : Int)^m := by
      exact_mod_cast hm
    rw [Int.natAbs_of_nonneg hA.le] at hmCast
    rw [Int.natAbs_of_nonneg hB.le] at hmCast
    exact hmCast

  have hncert :
      refProd x n ≤
        (3 : Int)^n * 2^(sumD (orbitD x) n) := by
    rw [hprod, hrhs]
    exact hmInt

  by_cases hn : 0 < n
  · exact ⟨n, hn, hncert⟩
  · have hN0 : N = 0 := by
      dsimp [n] at hn
      omega
    have hx1 : x = 1 := by
      simpa [hN0] using hN
    omega

theorem refined_universal_certificate_iff_descent :
    RefinedUniversalCertificate ↔ FluxionalDescent :=
  ⟨refined_universal_certificate_implies_descent,
   descent_implies_refined_universal_certificate⟩

end FluxionalInversion

namespace FluxionalInversion

/-- Universal eventual firing of the coarse v9 frequency certificate. -/
def CoarseUniversalCertificate : Prop :=
  ∀ x : Int, 3 ≤ x → x % 2 = 1 →
    ∃ n : Nat, 0 < n ∧ orbitWeightProduct x n ≤ 48^n

/-- Universal firing of the coarse v9 certificate implies FDC. -/
theorem coarse_universal_certificate_implies_descent
    (h : CoarseUniversalCertificate) :
    FluxionalDescent := by
  intro x hx hodd
  have hx3 : 3 ≤ x := by omega
  obtain ⟨n, hn, hcert⟩ := h x hx3 hodd

  by_cases hmin : ∀ j, j < n → 3 ≤ B^[j] x
  · exact ⟨n,
      orbit_descent_of_weightProduct_le
        x (by omega) hodd n hn hmin hcert⟩
  · push_neg at hmin
    obtain ⟨j, hj, hlt⟩ := hmin
    have p := iterate_preserves_pos_odd j x (by omega) hodd
    have h1 : B^[j] x = 1 := by omega
    exact ⟨j, by omega⟩

end FluxionalInversion

namespace FluxionalInversion

theorem orbitStepWeight_one (j : Nat) :
    orbitStepWeight 1 j = 35 := by
  unfold orbitStepWeight
  rw [orbitD_one]
  simp [stepWeight]

theorem orbitWeightProduct_after_reaches_one
    (x : Int) (N m : Nat)
    (hN : B^[N] x = 1) :
    orbitWeightProduct x (N + m) =
      orbitWeightProduct x N * 35^m := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Nat.add_succ, orbitWeightProduct_succ, ih]
      unfold orbitStepWeight
      unfold orbitD
      have hNm : B^[N + m] x = 1 :=
        iterate_after_reaches_one x N m hN
      rw [hNm, stepK_one, stepL_one]
      simp [stepWeight]
      ring

end FluxionalInversion

namespace FluxionalInversion

theorem descent_implies_coarse_universal_certificate
    (hFDC : FluxionalDescent) :
    CoarseUniversalCertificate := by
  intro x hx hodd

  obtain ⟨N, hN⟩ :=
    descent_implies_reduced_termination hFDC x (by omega) hodd

  have stepWeight_pos (d : Nat) : 0 < stepWeight d := by
    by_cases h2 : d = 2
    · simp [stepWeight, h2]
    · by_cases h3 : d = 3
      · simp [stepWeight, h2, h3]
      · simp [stepWeight, h2, h3]

  have hA : 0 < orbitWeightProduct x N := by
    unfold orbitWeightProduct
    apply Finset.prod_pos
    intro j hj
    exact stepWeight_pos (orbitD x j)

  have hAN : 0 < orbitWeightProduct x N := hA
  have hBN : 0 < 48^N := by positivity

  obtain ⟨m, hm⟩ :=
    thirtyfive_fortyeight_domination
      (orbitWeightProduct x N) (48^N) hAN hBN

  let n := N + m

  have hprod :
      orbitWeightProduct x n =
        orbitWeightProduct x N * 35^m := by
    exact orbitWeightProduct_after_reaches_one x N m hN

  have hrhs :
      48^n = 48^N * 48^m := by
    dsimp [n]
    rw [pow_add]

  have hcert :
      orbitWeightProduct x n ≤ 48^n := by
    rw [hprod, hrhs]
    exact hm

  by_cases hn : 0 < n
  · exact ⟨n, hn, hcert⟩
  · have hN0 : N = 0 := by
      dsimp [n] at hn
      omega
    have hx1 : x = 1 := by
      simpa [hN0] using hN
    omega

theorem coarse_universal_certificate_iff_descent :
    CoarseUniversalCertificate ↔ FluxionalDescent :=
  ⟨coarse_universal_certificate_implies_descent,
   descent_implies_coarse_universal_certificate⟩

end FluxionalInversion
