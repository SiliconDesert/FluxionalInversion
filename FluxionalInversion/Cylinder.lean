import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.LinearCombination
import FluxionalInversion.CycleCap

namespace FluxionalInversion

/-- A prescribed sequence of `(k,l)` valuation pairs. -/
abbrev VWord := Nat → Nat × Nat

def wd (w : VWord) (j : Nat) : Nat :=
  (w j).1 + (w j).2

def wc (w : VWord) (j : Nat) : Int :=
  2^((w j).1) - 1

def wD (w : VWord) (n : Nat) : Nat :=
  sumD (wd w) n

def wC (w : VWord) (n : Nat) : Int :=
  sumC (wd w) (wc w) n

def WValid (w : VWord) : Prop :=
  ∀ j, 1 ≤ (w j).1 ∧ 1 ≤ (w j).2

/-- The first `n` B-steps have the valuation pairs prescribed by `w`. -/
def Cyl (w : VWord) (n : Nat) (x : Int) : Prop :=
  ∀ j, j < n →
    stepK (B^[j] x) = (w j).1 ∧
    stepL (B^[j] x) = (w j).2

theorem wD_succ (w : VWord) (n : Nat) :
    wD w (n + 1) =
      wD w n + ((w n).1 + (w n).2) := by
  unfold wD sumD wd
  rw [Finset.sum_range_succ]

theorem wC_succ (w : VWord) (n : Nat) :
    wC w (n + 1) =
      9 * wC w n +
        (2^((w n).1) - 1) * 2^(wD w n) := by
  exact sumC_succ _ _ _

end FluxionalInversion

namespace FluxionalInversion

theorem two_pow_mul_odd_inj :
    ∀ (k l : Nat) (a b : Int),
      a % 2 = 1 → b % 2 = 1 →
      2^k * a = 2^l * b →
      k = l ∧ a = b := by
  intro k
  induction k with
  | zero =>
      intro l a b ha hb h
      cases l with
      | zero =>
          simp at h
          exact ⟨rfl, h⟩
      | succ l =>
          have e :
              (2 : Int)^(l+1) * b =
                2 * (2^l * b) := by ring
          rw [pow_zero, one_mul, e] at h
          generalize (2 : Int)^l * b = t at h
          omega
  | succ k ih =>
      intro l a b ha hb h
      cases l with
      | zero =>
          have e :
              (2 : Int)^(k+1) * a =
                2 * (2^k * a) := by ring
          rw [pow_zero, one_mul, e] at h
          generalize (2 : Int)^k * a = t at h
          omega
      | succ l =>
          have e1 :
              (2 : Int)^(k+1) * a =
                2 * (2^k * a) := by ring
          have e2 :
              (2 : Int)^(l+1) * b =
                2 * (2^l * b) := by ring
          rw [e1, e2] at h
          have h' :
              (2 : Int)^k * a = 2^l * b :=
            mul_left_cancel₀ (by norm_num) h
          have hh := ih l a b ha hb h'
          exact ⟨by omega, hh.2⟩

private theorem odd_aux
    (l : Nat) (hl : 1 ≤ l) (b : Int) :
    ((2 : Int)^l * b - 1) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 :=
    ⟨l - 1, by omega⟩
  have e :
      (2 : Int)^(m+1) * b =
        2 * (2^m * b) := by ring
  rw [e]
  generalize (2 : Int)^m * b = t
  omega

/-- A single `(k,l)` valuation class is one residue class
modulo `2^(k+l+1)`. -/
theorem step_iff
    (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    (stepK x = k ∧ stepL x = l) ↔
      (2 : Int)^(k+l+1) ∣
        9*x - 1 - 2^k * (2^l - 1) := by
  obtain ⟨hk', hl', h⟩ := B_branch x hx hodd
  have hb := (B_preserves_pos_odd x hx hodd).2
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at h
    obtain ⟨c, hc⟩ :
        ∃ c, B x = 2*c + 1 :=
      ⟨B x / 2, by omega⟩
    refine ⟨c, ?_⟩
    rw [hc] at h
    rw [pow_succ, pow_add]
    linear_combination (-1 : Int) * h
  · rintro ⟨s, hs⟩
    have hA :
        9*x - 1 =
          2^k * (2^l * (2*s + 1) - 1) := by
      rw [pow_succ, pow_add] at hs
      linear_combination hs

    have hB :
        9*x - 1 =
          2^(stepK x) *
            (2^(stepL x) * B x - 1) := by
      rw [pow_add] at h
      calc
        9*x - 1
            = (2^(stepK x) * 2^(stepL x) * B x
                - 2^(stepK x)) := by
                  linarith
        _ = 2^(stepK x) *
              (2^(stepL x) * B x - 1) := by
                  ring

    have ho1 := odd_aux l hl (2*s + 1)
    have ho2 := odd_aux (stepL x) hl' (B x)

    obtain ⟨hkk, hq⟩ :=
      two_pow_mul_odd_inj
        (stepK x) k _ _ ho2 ho1
        (hB.symm.trans hA)

    have hq' :
        (2 : Int)^(stepL x) * B x =
          2^l * (2*s + 1) := by
      linarith

    obtain ⟨hll, _⟩ :=
      two_pow_mul_odd_inj
        (stepL x) l _ _ hb (by omega) hq'

    exact ⟨hkk, hll⟩

end FluxionalInversion

namespace FluxionalInversion

theorem sumD_congr
    (d d' : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n → d j = d' j) :
    sumD d n = sumD d' n :=
  Finset.sum_congr rfl
    (fun j hj => h j (Finset.mem_range.1 hj))

theorem sumC_congr
    (d d' : Nat → Nat)
    (c c' : Nat → Int)
    (n : Nat)
    (hd : ∀ j, j < n → d j = d' j)
    (hc : ∀ j, j < n → c j = c' j) :
    sumC d c n = sumC d' c' n := by
  unfold sumC
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  rw [hc j hj',
      sumD_congr d d' j
        (fun i hi => hd i (by omega))]

/-- The all-branch iterate identity specialized to a prescribed valuation word. -/
theorem cyl_identity
    (w : VWord) (n : Nat) (x : Int)
    (hx : 0 < x) (hodd : x % 2 = 1)
    (hc : Cyl w n x) :
    2^(wD w n) * B^[n] x =
      9^n * x + wC w n := by
  have h :=
    all_branch_iterate_identity x hx hodd n

  have hd :
      ∀ j, j < n →
        orbitD x j = wd w j := by
    intro j hj
    unfold orbitD wd
    rw [(hc j hj).1, (hc j hj).2]

  have hcc :
      ∀ j, j < n →
        orbitC x j = wc w j := by
    intro j hj
    unfold orbitC wc
    rw [(hc j hj).1]

  rw [sumD_congr _ _ n hd,
      sumC_congr _ _ _ _ n hd hcc] at h

  unfold wD wC
  exact h

end FluxionalInversion

namespace FluxionalInversion

/-- Forward half of the cylinder theorem:
a realized valuation word satisfies its single terminal residue condition. -/
theorem cyl_dvd
    (w : VWord) (hw : WValid w)
    (n : Nat) (x : Int)
    (hx : 0 < x) (hodd : x % 2 = 1)
    (hc : Cyl w n x) :
    (2 : Int)^(wD w n + 1) ∣
      9^n * x + wC w n - 2^(wD w n) := by
  have hid := cyl_identity w n x hx hodd hc
  have hp := iterate_preserves_pos_odd n x hx hodd
  obtain ⟨s, hs⟩ :
      ∃ s : Int, B^[n] x = 2*s + 1 :=
    ⟨B^[n] x / 2, by omega⟩

  refine ⟨s, ?_⟩
  rw [← hid, hs, pow_succ]
  ring

end FluxionalInversion

namespace FluxionalInversion

theorem cyl_dvd_prefix
    (w : VWord) (hw : WValid w)
    (n : Nat) (x : Int)
    (hbig :
      (2 : Int)^(wD w (n+1) + 1) ∣
        9^(n+1) * x + wC w (n+1) -
          2^(wD w (n+1))) :
    (2 : Int)^(wD w n + 1) ∣
      9^n * x + wC w n - 2^(wD w n) := by
  obtain ⟨hk, hl⟩ := hw n

  have hDs := wD_succ w n
  have hCs := wC_succ w n

  have hpow :
      wD w n + 1 ≤ wD w (n+1) + 1 := by
    rw [hDs]
    omega

  have hsmall :
      (2 : Int)^(wD w n + 1) ∣
        9^(n+1) * x + wC w (n+1) -
          2^(wD w (n+1)) :=
    dvd_trans (pow_dvd_pow 2 hpow) hbig

  have heven :
      (2 : Int) ∣
        8 + 2^((w n).1) -
          2^((w n).1 + (w n).2) := by
    have h1 :
        (2 : Int) ∣ 2^((w n).1) :=
      dvd_pow_self 2 (by omega)
    have h2 :
        (2 : Int) ∣
          2^((w n).1 + (w n).2) :=
      dvd_pow_self 2 (by omega)
    exact dvd_sub (dvd_add (by norm_num) h1) h2

  obtain ⟨e, he⟩ := heven

  have hsplit :
      9 * (9^n * x + wC w n - 2^(wD w n))
        =
      (9^(n+1) * x + wC w (n+1) -
          2^(wD w (n+1)))
        - 2^(wD w n) * (2*e) := by
    rw [← he, hCs, hDs]
    ring

  have h9 :
      (2 : Int)^(wD w n + 1) ∣
        9 * (9^n * x + wC w n - 2^(wD w n)) := by
    rw [hsplit]
    refine dvd_sub hsmall ?_
    refine ⟨e, ?_⟩
    rw [pow_succ]
    ring

  have hcop :
      IsCoprime ((2 : Int)^(wD w n + 1)) 9 :=
    (show IsCoprime (2 : Int) 9 from
      ⟨-4, 1, by norm_num⟩).pow_left

  apply hcop.dvd_of_dvd_mul_right
  simpa [mul_comm] using h9

end FluxionalInversion

namespace FluxionalInversion

/-- Converse cylinder theorem: the terminal residue condition forces the
entire prescribed valuation word. -/
theorem cyl_of_dvd
    (w : VWord) (hw : WValid w) :
    ∀ (n : Nat) (x : Int),
      0 < x → x % 2 = 1 →
      (2 : Int)^(wD w n + 1) ∣
        9^n * x + wC w n - 2^(wD w n) →
      Cyl w n x := by
  intro n
  induction n with
  | zero =>
      intro x hx hodd hdiv
      intro j hj
      omega

  | succ n ih =>
      intro x hx hodd hdiv

      have hprefix :
          (2 : Int)^(wD w n + 1) ∣
            9^n * x + wC w n - 2^(wD w n) :=
        cyl_dvd_prefix w hw n x hdiv

      have hcn : Cyl w n x :=
        ih x hx hodd hprefix

      have hid :=
        cyl_identity w n x hx hodd hcn

      obtain ⟨hk, hl⟩ := hw n
      have p :=
        iterate_preserves_pos_odd n x hx hodd

      have hDs := wD_succ w n
      have hCs := wC_succ w n

      have key :
          9^(n+1) * x + wC w (n+1) -
              2^(wD w (n+1))
            =
          2^(wD w n) *
            (9 * B^[n] x - 1 -
              2^((w n).1) *
                (2^((w n).2) - 1)) := by
        rw [hCs, hDs]
        calc
          9^(n+1) * x +
                (9 * wC w n +
                  (2^((w n).1) - 1) *
                    2^(wD w n)) -
                2^(wD w n +
                  ((w n).1 + (w n).2))
              =
            9 * (9^n * x + wC w n) +
              (2^((w n).1) - 1) *
                2^(wD w n) -
              2^(wD w n) *
                2^((w n).1 + (w n).2) := by
                  rw [pow_succ, pow_add]
                  ring
          _ =
            2^(wD w n) *
              (9 * B^[n] x - 1 -
                2^((w n).1) *
                  (2^((w n).2) - 1)) := by
                  rw [← hid]
                  rw [pow_add]
                  ring

      have hfactor :
          (2 : Int)^(wD w (n+1) + 1)
            =
          2^(wD w n) *
            2^((w n).1 + (w n).2 + 1) := by
        rw [hDs]
        rw [show
          wD w n + ((w n).1 + (w n).2) + 1 =
            wD w n + ((w n).1 + (w n).2 + 1) by omega]
        rw [pow_add]

      rw [key, hfactor] at hdiv

      have hstep :
          (2 : Int)^((w n).1 + (w n).2 + 1) ∣
            9 * B^[n] x - 1 -
              2^((w n).1) *
                (2^((w n).2) - 1) := by
        exact
          (mul_dvd_mul_iff_left
            (pow_ne_zero _ (by norm_num :
              (2 : Int) ≠ 0))).1 hdiv

      have hpair :
          stepK (B^[n] x) = (w n).1 ∧
          stepL (B^[n] x) = (w n).2 :=
        (step_iff
          (w n).1 (w n).2 hk hl
          (B^[n] x) p.1 p.2).2 hstep

      intro j hj
      by_cases hjn : j < n
      · exact hcn j hjn
      · have hjeq : j = n := by omega
        subst j
        exact hpair

end FluxionalInversion

namespace FluxionalInversion

/--
**Exact cylinder theorem.**

For every valid finite valuation word, the positive odd starting values
realizing that word are exactly those satisfying one congruence modulo
`2^(D_n+1)`.
-/
theorem cyl_iff
    (w : VWord) (hw : WValid w)
    (n : Nat) (x : Int)
    (hx : 0 < x) (hodd : x % 2 = 1) :
    Cyl w n x ↔
      (2 : Int)^(wD w n + 1) ∣
        9^n * x + wC w n - 2^(wD w n) := by
  constructor
  · exact cyl_dvd w hw n x hx hodd
  · exact cyl_of_dvd w hw n x hx hodd

end FluxionalInversion

namespace FluxionalInversion

/--
Two integers satisfying the terminal cylinder congruence for the same word
are congruent modulo `2^(D_n+1)`.
-/
theorem cylinder_residue_unique
    (w : VWord) (n : Nat)
    (x y : Int)
    (hx :
      (2 : Int)^(wD w n + 1) ∣
        9^n * x + wC w n - 2^(wD w n))
    (hy :
      (2 : Int)^(wD w n + 1) ∣
        9^n * y + wC w n - 2^(wD w n)) :
    (2 : Int)^(wD w n + 1) ∣ x - y := by

  have hmul :
      (2 : Int)^(wD w n + 1) ∣
        9^n * (x - y) := by
    have hsub := dvd_sub hx hy
    convert hsub using 1 <;> ring

  have hcop :
      IsCoprime
        ((2 : Int)^(wD w n + 1))
        (9^n : Int) := by
    have h29 :
        IsCoprime (2 : Int) 9 :=
      ⟨-4, 1, by norm_num⟩
    exact h29.pow_left.pow_right

  exact hcop.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using hmul)

end FluxionalInversion

namespace FluxionalInversion

/-- The terminal cylinder congruence always has an integer solution. -/
theorem cylinder_residue_exists
    (w : VWord) (n : Nat) :
    ∃ x : Int,
      (2 : Int)^(wD w n + 1) ∣
        9^n * x + wC w n - 2^(wD w n) := by

  have h29 :
      IsCoprime (2 : Int) 9 :=
    ⟨-4, 1, by norm_num⟩

  have hcop :
      IsCoprime
        ((2 : Int)^(wD w n + 1))
        (9^n : Int) :=
    h29.pow_left.pow_right

  rcases hcop with ⟨u, v, huv⟩

  let r : Int :=
    2^(wD w n) - wC w n

  refine ⟨v * r, ?_⟩

  refine ⟨-u * r, ?_⟩

  dsimp [r]
  linear_combination
    (2^(wD w n) - wC w n) * huv

end FluxionalInversion

namespace FluxionalInversion

/--
Every terminal cylinder condition is represented by exactly one residue class
modulo `2^(D_n+1)`.
-/
theorem cylinder_single_residue_class
    (w : VWord) (n : Nat) :
    ∃ r : Int,
      (2 : Int)^(wD w n + 1) ∣
        9^n * r + wC w n - 2^(wD w n)
      ∧
      ∀ x : Int,
        ((2 : Int)^(wD w n + 1) ∣
            9^n * x + wC w n - 2^(wD w n))
          ↔
        (2 : Int)^(wD w n + 1) ∣ x - r := by

  obtain ⟨r, hr⟩ :=
    cylinder_residue_exists w n

  refine ⟨r, hr, ?_⟩
  intro x
  constructor

  · intro hx
    exact cylinder_residue_unique w n x r hx hr

  · intro hxr
    obtain ⟨q, hq⟩ := hxr
    obtain ⟨s, hs⟩ := hr

    refine ⟨s + 9^n * q, ?_⟩
    have hxeq :
        x = r + (2 : Int)^(wD w n + 1) * q := by
      linarith
    rw [hxeq]
    linear_combination hs

end FluxionalInversion

namespace FluxionalInversion

/-- A residue class has exactly one representative in a complete positive
modulus block `[0,M)`. -/
theorem one_residue_in_complete_block
    (M r : Int)
    (hM : 0 < M)
    (hr0 : 0 ≤ r)
    (hrM : r < M) :
    ({x ∈ Finset.Ico (0 : Int) M |
        x ≡ r [ZMOD M]}).card = 1 := by
  have hrmem :
      r ∈ {x ∈ Finset.Ico (0 : Int) M |
        x ≡ r [ZMOD M]} := by
    simp [hr0, hrM]

  have huniq :
      ∀ x ∈ {x ∈ Finset.Ico (0 : Int) M |
        x ≡ r [ZMOD M]}, x = r := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    rcases hx with ⟨⟨hx0, hxM⟩, hmod⟩
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨q, hq⟩ := hmod
    have hbound1 : -M < x - r := by omega
    have hbound2 : x - r < M := by omega
    have hxr : x - r = -(M * q) := by
      linarith
    have hq0 : q = 0 := by
      rw [hxr] at hbound1 hbound2
      nlinarith
    rw [hq0] at hq
    omega

  rw [Finset.card_eq_one]
  refine ⟨r, ?_⟩
  apply Finset.ext
  intro x
  simp only [Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_singleton]
  constructor
  · intro hx
    exact huniq x (by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact hx)
  · intro hx
    subst x
    exact ⟨⟨hr0, hrM⟩, Int.ModEq.refl r⟩

end FluxionalInversion

namespace FluxionalInversion

/-- Every cylinder congruence has a canonical representative in the complete
block `[0, 2^(D_n+1))`. -/
theorem cylinder_canonical_representative
    (w : VWord) (n : Nat) :
    ∃ r : Int,
      0 ≤ r ∧
      r < (2 : Int)^(wD w n + 1) ∧
      ((2 : Int)^(wD w n + 1) ∣
        9^n * r + wC w n - 2^(wD w n)) := by

  obtain ⟨a, ha⟩ :=
    cylinder_residue_exists w n

  let M : Int := (2 : Int)^(wD w n + 1)
  let r : Int := a % M

  have hM : 0 < M := by
    dsimp [M]
    positivity

  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact Int.emod_nonneg a hM.ne'

  have hrM : r < M := by
    dsimp [r]
    exact Int.emod_lt_of_pos a hM

  refine ⟨r, hr0, hrM, ?_⟩

  have har : M ∣ a - r := by
    refine ⟨a / M, ?_⟩
    dsimp [r]
    have hdivmod := Int.emod_add_mul_ediv a M
    linarith

  have hmod : M ∣ r - a := by
    obtain ⟨q, hq⟩ := har
    refine ⟨-q, ?_⟩
    linarith

  obtain ⟨q, hq⟩ := hmod
  obtain ⟨s, hs⟩ := ha

  refine ⟨s + 9^n * q, ?_⟩
  dsimp [M] at hq ⊢
  have hre :
      r = a + (2 : Int)^(wD w n + 1) * q := by
    linarith
  rw [hre]
  linear_combination hs

end FluxionalInversion

namespace FluxionalInversion

/--
The terminal congruence of a valuation word occupies exactly one element
of a complete residue block modulo `2^(D_n+1)`.
-/
theorem cylinder_complete_block_count
    (w : VWord) (n : Nat) :
    ({x ∈ Finset.Ico (0 : Int)
          ((2 : Int)^(wD w n + 1)) |
        (2 : Int)^(wD w n + 1) ∣
          9^n * x + wC w n - 2^(wD w n)}).card = 1 := by

  obtain ⟨r, hr0, hrM, hr⟩ :=
    cylinder_canonical_representative w n

  let M : Int := (2 : Int)^(wD w n + 1)

  have hM : 0 < M := by
    dsimp [M]
    positivity

  have hclass :
      ∀ x : Int,
        ((2 : Int)^(wD w n + 1) ∣
            9^n * x + wC w n - 2^(wD w n))
          ↔
        x ≡ r [ZMOD M] := by
    intro x
    rw [Int.modEq_iff_dvd]
    constructor
    · intro hx
      have hu :=
        cylinder_residue_unique w n x r hx hr
      dsimp [M]
      simpa only [neg_sub] using (dvd_neg.mpr hu)
    · intro hx
      have hx' :
          (2 : Int)^(wD w n + 1) ∣ x - r := by
        dsimp [M] at hx
        simpa only [neg_sub] using (dvd_neg.mpr hx)
      obtain ⟨q, hq⟩ := hx'
      obtain ⟨s, hs⟩ := hr
      refine ⟨s + 9^n*q, ?_⟩
      have hxeq :
          x = r +
            (2 : Int)^(wD w n + 1) * q := by
        linarith
      rw [hxeq]
      linear_combination hs

  have hcount :=
    one_residue_in_complete_block
      M r hM hr0 hrM

  dsimp [M] at hcount
  have hfin :
      {x ∈ Finset.Ico (0 : Int)
          ((2 : Int)^(wD w n + 1)) |
        (2 : Int)^(wD w n + 1) ∣
          9^n * x + wC w n - 2^(wD w n)}
        =
      {x ∈ Finset.Ico (0 : Int)
          ((2 : Int)^(wD w n + 1)) |
        x ≡ r [ZMOD (2 : Int)^(wD w n + 1)]} := by
    apply Finset.filter_congr
    intro x hx
    exact hclass x

  rw [hfin]
  exact hcount

end FluxionalInversion

namespace FluxionalInversion

/-- The power-of-two modulus weight of a valuation word factors exactly
over its individual `(k,l)` pairs. -/
theorem cylinder_weight_factorization
    (w : VWord) (n : Nat) :
    (2 : Nat)^(wD w n)
      =
    ∏ j ∈ Finset.range n,
      2^((w j).1 + (w j).2) := by
  unfold wD sumD wd
  rw [Finset.prod_pow_eq_pow_sum]

end FluxionalInversion
