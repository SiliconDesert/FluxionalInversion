import FluxionalInversion.Cycles
import FluxionalInversion.Dichotomy

namespace FluxionalInversion

/-
v9 candidate: frequency-weight descent machinery.

This module is intentionally conditional.  It does NOT prove FDC or FIC.
Its purpose is to turn valuation-frequency information along a positive
non-descending B-orbit into an explicit descent certificate.
-/

/-- Coarse weight attached to the total two-adic exponent of one B-step. -/
def stepWeight (d : Nat) : Nat :=
  if d = 2 then 116
  else if d = 3 then 62
  else 35

/--
Desired v9 one-step estimate, d = 2 case.

The hypotheses expose the all-branch step data explicitly so that this theorem
can be proved directly from `all_branch_step_identity`.
-/
theorem step_bound_d2
    (x y : Int)
    (d : Nat)
    (hx : 3 ≤ x)
    (hy : y = B x)
    (hd : d = 2)
    (hstep : (2 : Int)^d * y < 9 * x + (2 : Int)^(d - 1)) :
    48 * y < 116 * x := by
  subst y
  subst d
  norm_num at hstep ⊢
  omega

/-- Desired v9 one-step estimate, d = 3 case. -/
theorem step_bound_d3
    (x y : Int)
    (d : Nat)
    (hx : 3 ≤ x)
    (hy : y = B x)
    (hd : d = 3)
    (hstep : (2 : Int)^d * y < 9 * x + (2 : Int)^(d - 1)) :
    48 * y < 62 * x := by
  subst y
  subst d
  norm_num at hstep ⊢
  omega

/--
Desired v9 high-exponent estimate.

For d ≥ 4 the d = 4 case is the weakest, yielding the uniform factor 35/48.
-/
theorem step_bound_dge4
    (x y : Int)
    (d : Nat)
    (hx : 3 ≤ x)
    (hy : y = B x)
    (hd : 4 ≤ d)
    (hstep : (2 : Int)^d * y < 9 * x + (2 : Int)^(d - 1)) :
    48 * y < 35 * x := by
  subst y
  /-
  This is the only theorem in the candidate likely to need a small amount of
  compiler-guided adjustment.  Mathematically it follows by dividing the
  displayed inequality by 2^(d-4), using d ≥ 4 and x ≥ 3.
  -/
  have hp : 0 < (2 : Int)^(d - 4) := by positivity
  have hpow : (2 : Int)^d = 16 * (2 : Int)^(d - 4) := by
    rw [show d = 4 + (d - 4) by omega, pow_add]
    norm_num
  have hpow' : (2 : Int)^(d - 1) = 8 * (2 : Int)^(d - 4) := by
    rw [show d - 1 = 3 + (d - 4) by omega, pow_add]
    norm_num
  rw [hpow, hpow'] at hstep
  nlinarith

/--
Unified weight form of the one-step estimate.

`stepWeight d` is 116 for d=2, 62 for d=3, and 35 for d≥4.
-/
theorem step_weight_bound
    (x y : Int)
    (d : Nat)
    (hx : 3 ≤ x)
    (hy : y = B x)
    (hd : 2 ≤ d)
    (hstep : (2 : Int)^d * y < 9 * x + (2 : Int)^(d - 1)) :
    48 * y < (stepWeight d : Int) * x := by
  by_cases h2 : d = 2
  · simp [stepWeight, h2]
    exact step_bound_d2 x y d hx hy h2 hstep
  by_cases h3 : d = 3
  · simp [stepWeight, h2, h3]
    exact step_bound_d3 x y d hx hy h3 hstep
  have h4 : 4 ≤ d := by omega
  simp [stepWeight, h2, h3]
  exact step_bound_dge4 x y d hx hy h4 hstep

/-
The orbit-product and count-form theorems are intentionally added after the
four one-step lemmas compile against the exact v8 API.  This keeps compiler
feedback local and avoids hiding an API mismatch inside a large induction.

Target next statements:

  48^n * (B^[n] x)
    < (∏ j in Finset.range n, stepWeight (stepD (B^[j] x))) * x

for a positive non-descending segment, followed by its contrapositive descent
certificate.

No theorem in this file asserts that every orbit eventually satisfies the
weight threshold.
-/


/-- Weight assigned to the actual exponent at return `j` of the `B` orbit. -/
def orbitStepWeight (x : Int) (j : Nat) : Nat :=
  stepWeight (orbitD x j)

/-- Product of the first `n` frequency weights along the actual `B` orbit. -/
def orbitWeightProduct (x : Int) (n : Nat) : Nat :=
  ∏ j ∈ Finset.range n, orbitStepWeight x j

@[simp]
theorem orbitWeightProduct_zero (x : Int) :
    orbitWeightProduct x 0 = 1 := by
  simp [orbitWeightProduct]

theorem orbitWeightProduct_succ (x : Int) (n : Nat) :
    orbitWeightProduct x (n + 1) =
      orbitWeightProduct x n * orbitStepWeight x n := by
  simp [orbitWeightProduct, Finset.prod_range_succ]

/--
Every actual positive odd B-step has exponent at least 2.
-/
theorem orbitD_ge_two
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (j : Nat) :
    2 ≤ orbitD x j := by
  have p := iterate_preserves_pos_odd j x hx hodd
  obtain ⟨hk, hl, _⟩ := B_branch (B^[j] x) p.1 p.2
  unfold orbitD
  omega

/--
The affine correction of an actual B-step is strictly below 2^(d-1).
-/
theorem orbitC_lt_halfPowD
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) (j : Nat) :
    orbitC x j < (2 : Int)^(orbitD x j - 1) := by
  have p := iterate_preserves_pos_odd j x hx hodd
  obtain ⟨hk, hl, _⟩ := B_branch (B^[j] x) p.1 p.2
  have hle :
      stepK (B^[j] x) ≤ orbitD x j - 1 := by
    unfold orbitD
    omega
  have hp :
      (2 : Int)^(stepK (B^[j] x)) ≤
        2^(orbitD x j - 1) := by
    exact pow_le_pow_right₀ (by norm_num) hle
  unfold orbitC
  omega

/--
Actual one-step frequency-weight estimate along a positive odd B-orbit.

The lower bound `3 ≤ B^[j] x` is the non-descent/minimal-counterexample
hypothesis used to make the affine correction uniformly small.
-/
theorem orbit_step_weight_bound
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1)
    (j : Nat) (hmin : 3 ≤ B^[j] x) :
    48 * B^[j+1] x <
      (orbitStepWeight x j : Int) * B^[j] x := by
  have hd := orbitD_ge_two x hx hodd j
  have hr := orbit_recurrence x hx hodd j
  have hc := orbitC_lt_halfPowD x hx hodd j
  have hs :
      (2 : Int)^(orbitD x j) * B^[j+1] x <
        9 * B^[j] x + (2 : Int)^(orbitD x j - 1) := by
    linarith
  exact step_weight_bound
    (B^[j] x) (B^[j+1] x) (orbitD x j)
    hmin
    (by
      rw [Function.iterate_succ_apply'])
    hd
    hs

/--
Finite product frequency bound along the actual B-orbit.

If every state through the first `n` returns stays at least 3, then the
weighted product dominates `48^n` times the endpoint.
-/
theorem orbit_weight_product_bound
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1)
    (n : Nat)
    (hmin : ∀ j, j < n → 3 ≤ B^[j] x) :
    (48 : Int)^n * B^[n] x ≤
      (orbitWeightProduct x n : Int) * x := by
  induction n with
  | zero =>
      simp [orbitWeightProduct]
  | succ n ih =>
      have hprefix :
          ∀ j, j < n → 3 ≤ B^[j] x := by
        intro j hj
        exact hmin j (by omega)

      have hi := ih hprefix

      have hnmin : 3 ≤ B^[n] x :=
        hmin n (by omega)

      have hs :=
        orbit_step_weight_bound x hx hodd n hnmin

      have hp := iterate_preserves_pos_odd n x hx hodd
      have hBn : 0 < B^[n] x := hp.1

      have hw :
          0 < (orbitStepWeight x n : Int) := by
        unfold orbitStepWeight stepWeight
        by_cases h2 : orbitD x n = 2
        · simp [h2]
        · by_cases h3 : orbitD x n = 3
          · simp [h2, h3]
          · simp [h2, h3]

      have h48 : 0 < (48 : Int) := by norm_num

      have h1 :
          48 * ((48 : Int)^n * B^[n+1] x) <
            (48 : Int)^n *
              ((orbitStepWeight x n : Int) * B^[n] x) := by
        have hm :
            (48 : Int)^n * (48 * B^[n+1] x) <
              (48 : Int)^n *
                ((orbitStepWeight x n : Int) * B^[n] x) := by
          exact mul_lt_mul_of_pos_left hs (by positivity)
        nlinarith

      have h2 :
          (48 : Int)^n *
              ((orbitStepWeight x n : Int) * B^[n] x) ≤
            (orbitStepWeight x n : Int) *
              ((orbitWeightProduct x n : Int) * x) := by
        calc
          (48 : Int)^n *
                ((orbitStepWeight x n : Int) * B^[n] x)
              =
            (orbitStepWeight x n : Int) *
                ((48 : Int)^n * B^[n] x) := by ring
          _ ≤
            (orbitStepWeight x n : Int) *
                ((orbitWeightProduct x n : Int) * x) := by
              exact mul_le_mul_of_nonneg_left hi hw.le

      rw [orbitWeightProduct_succ, pow_succ]
      have hstrict :
          (48 : Int)^n * 48 * B^[n+1] x <
            ↑(orbitWeightProduct x n * orbitStepWeight x n) * x := by
        calc
          (48 : Int)^n * 48 * B^[n+1] x
              =
            48 * ((48 : Int)^n * B^[n+1] x) := by ring
          _ <
            (48 : Int)^n *
              ((orbitStepWeight x n : Int) * B^[n] x) := h1
          _ ≤
            (orbitStepWeight x n : Int) *
              ((orbitWeightProduct x n : Int) * x) := h2
          _ =
            ↑(orbitWeightProduct x n * orbitStepWeight x n) * x := by
              simp
              ring
      exact hstrict.le

/--
Strict product form for every nonempty prefix.
-/
theorem orbit_weight_product_bound_strict
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1)
    (n : Nat) (hn : 0 < n)
    (hmin : ∀ j, j < n → 3 ≤ B^[j] x) :
    (48 : Int)^n * B^[n] x <
      (orbitWeightProduct x n : Int) * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)

  have hprefix :
      ∀ j, j < m → 3 ≤ B^[j] x := by
    intro j hj
    exact hmin j (by omega)

  have hi :=
    orbit_weight_product_bound x hx hodd m hprefix

  have hmmin : 3 ≤ B^[m] x :=
    hmin m (by omega)

  have hs :=
    orbit_step_weight_bound x hx hodd m hmmin

  have hw :
      0 < (orbitStepWeight x m : Int) := by
    unfold orbitStepWeight stepWeight
    by_cases h2 : orbitD x m = 2
    · simp [h2]
    · by_cases h3 : orbitD x m = 3
      · simp [h2, h3]
      · simp [h2, h3]

  have h1 :
      (48 : Int)^m * (48 * B^[m+1] x) <
        (48 : Int)^m *
          ((orbitStepWeight x m : Int) * B^[m] x) := by
    exact mul_lt_mul_of_pos_left hs (by positivity)

  have h2 :
      (48 : Int)^m *
          ((orbitStepWeight x m : Int) * B^[m] x) ≤
        (orbitStepWeight x m : Int) *
          ((orbitWeightProduct x m : Int) * x) := by
    calc
      (48 : Int)^m *
            ((orbitStepWeight x m : Int) * B^[m] x)
          =
        (orbitStepWeight x m : Int) *
            ((48 : Int)^m * B^[m] x) := by ring
      _ ≤
        (orbitStepWeight x m : Int) *
            ((orbitWeightProduct x m : Int) * x) := by
          exact mul_le_mul_of_nonneg_left hi hw.le

  rw [orbitWeightProduct_succ, pow_succ]

  calc
    (48 : Int)^m * 48 * B^[m+1] x
        =
      (48 : Int)^m * (48 * B^[m+1] x) := by ring
    _ <
      (48 : Int)^m *
        ((orbitStepWeight x m : Int) * B^[m] x) := h1
    _ ≤
      (orbitStepWeight x m : Int) *
        ((orbitWeightProduct x m : Int) * x) := h2
    _ =
      ↑(orbitWeightProduct x m * orbitStepWeight x m) * x := by
        simp
        ring

theorem orbit_descent_of_weightProduct_le
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1)
    (n : Nat) (hn : 0 < n)
    (hmin : ∀ j, j < n → 3 ≤ B^[j] x)
    (hw : orbitWeightProduct x n ≤ 48^n) :
    B^[n] x < x := by
  have hp :=
    orbit_weight_product_bound_strict x hx hodd n hn hmin
  by_contra h
  have hnd : x ≤ B^[n] x := by
    omega
  have hw' :
      (orbitWeightProduct x n : Int) ≤
        (48 : Int)^n := by
    exact_mod_cast hw
  have hxpos : 0 < x := hx
  have hpow : 0 ≤ (48 : Int)^n := by
    positivity
  have hleft :
      (48 : Int)^n * x ≤
        (48 : Int)^n * B^[n] x := by
    nlinarith
  have hright :
      (orbitWeightProduct x n : Int) * x ≤
        (48 : Int)^n * x := by
    nlinarith
  nlinarith

/--
Necessary frequency condition for a non-descending prefix.

If the nth B-return has not dropped below x, then the orbit weight product
must strictly exceed 48^n.
-/
theorem orbit_weightProduct_gt_of_nondescending
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1)
    (n : Nat) (hn : 0 < n)
    (hmin : ∀ j, j < n → 3 ≤ B^[j] x)
    (hnd : x ≤ B^[n] x) :
    48^n < orbitWeightProduct x n := by
  by_contra h
  have hw : orbitWeightProduct x n ≤ 48^n := by
    omega
  have hd :=
    orbit_descent_of_weightProduct_le
      x hx hodd n hn hmin hw
  omega

/--
FDC-counterexample form of the frequency condition.

For a positive odd x > 1 whose entire B-orbit never drops below x, every
nonempty prefix has weight product strictly larger than 48^n.
-/
theorem nondescending_orbit_frequency_bound
    (x : Int)
    (hx : 1 < x)
    (hodd : x % 2 = 1)
    (hnd : ∀ n, x ≤ B^[n] x)
    (n : Nat) (hn : 0 < n) :
    48^n < orbitWeightProduct x n := by
  have hxpos : 0 < x := by omega
  have hmin :
      ∀ j, j < n → 3 ≤ B^[j] x := by
    intro j hj
    have hjx := hnd j
    omega
  exact orbit_weightProduct_gt_of_nondescending
    x hxpos hodd n hn hmin (hnd n)

end FluxionalInversion
