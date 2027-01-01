import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas
import FluxionalInversion.ExpandingBranches
import FluxionalInversion.BranchArithmetic
import FluxionalInversion.OddPartLemmas

namespace FluxionalInversion

inductive Branch
| E | F | G
deriving DecidableEq, Repr

def BranchHolds : Branch -> Int -> Prop
| .E, x => IsE x
| .F, x => IsF x
| .G, x => IsG x

def Realizes : Int -> List Branch -> Prop
| _, [] => True
| x, b :: bs => BranchHolds b x ∧ Realizes (B x) bs

theorem B_eq_of (x a b c : Int) (k l : Nat)
    (h1 : T x = -((2^k : Nat) * a)) (ha : 0 < a) (hao : a % 2 = 1)
    (h2 : T (-a) = (2^l : Nat) * b) (hb : 0 < b) (hbo : b % 2 = 1)
    (hc : b = c) : B x = c := by
  have strip : ∀ (m : Nat) (q : Int), 0 < q → q % 2 = 1 →
      oddPart ((2^m : Nat) * q) = q := by
    intro m q hq ho
    have e : ((q.natAbs : Nat) : Int) = q := by omega
    have := oddPart_eq_of_pos_two_pow_mul ((2^m : Nat) * q) q.natAbs m
      (Int.mul_pos (by exact_mod_cast Nat.two_pow_pos m) hq)
      (by omega) (by omega) (by rw [Nat.cast_mul, e])
    rw [this, e]
  have neg : ∀ y : Int, oddPart (-y) = -oddPart y := by
    intro y
    simp [oddPart, Int.sign_neg, Int.natAbs_neg]
  have hA : A x = -a := by rw [A, h1, neg, strip k a ha hao]
  rw [B, hA, A, h2, strip l b hb hbo, hc]

/-- On its branch, the return map is the affine map E. Needs `0 < x`. -/
theorem B_eq_E (x : Int) (hx : 0 < x) (h : IsE x) : B x = E x := by
  obtain ⟨q, rfl⟩ := (isE_iff_exists x).1 h
  refine B_eq_of _ (36*q+13) (18*q+7) _ 0 0 ?_ (by omega) (by omega) ?_
    (by omega) (by omega) ?_
  · rw [T_pos_odd _ hx (by omega)]; omega
  · rw [T_neg_odd _ (by omega) (by omega)]; omega
  · unfold FluxionalInversion.E; omega

theorem B_eq_F (x : Int) (hx : 0 < x) (h : IsF x) : B x = F x := by
  obtain ⟨q, rfl⟩ := (isF_iff_exists x).1 h
  refine B_eq_of _ (72*q+67) (18*q+17) _ 0 1 ?_ (by omega) (by omega) ?_
    (by omega) (by omega) ?_
  · rw [T_pos_odd _ hx (by omega)]; omega
  · rw [T_neg_odd _ (by omega) (by omega)]; omega
  · unfold FluxionalInversion.F; omega

theorem B_eq_G (x : Int) (hx : 0 < x) (h : IsG x) : B x = G x := by
  obtain ⟨q, rfl⟩ := (isG_iff_exists x).1 h
  refine B_eq_of _ (36*q+29) (18*q+15) _ 1 0 ?_ (by omega) (by omega) ?_
    (by omega) (by omega) ?_
  · rw [T_pos_odd _ hx (by omega)]; omega
  · rw [T_neg_odd _ (by omega) (by omega)]; omega
  · unfold FluxionalInversion.G; omega

/-- One backward lifting step, uniform over the three branches. -/
theorem lift (P s c r : Int) (N : Nat) (hc : c % 2 = 1) (hr : r % 2 = 1)
    (hP : 0 < P) (hs : 0 < s) :
    ∃ q0 : Int, 0 ≤ q0 ∧ ∀ m : Int, 0 ≤ m →
      ∃ t : Int, 0 ≤ t ∧ 18 * (q0 + 2^N * m) + c = r + 2^N * t := by
  have cop : IsCoprime (9 : Int) (2^N) :=
    (show IsCoprime (9 : Int) 2 from ⟨1, -4, by norm_num⟩).pow_right
  obtain ⟨u, w, huw⟩ := cop
  obtain ⟨h, hh⟩ : ∃ h : Int, r - c = 2 * h := ⟨(r - c) / 2, by omega⟩
  set K : Int := |h * w| + |u * h| with hK
  have hK0 : 0 ≤ K := by positivity
  have h2N : (1 : Int) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hKN : K ≤ 2^N * K := le_mul_of_one_le_left hK0 h2N
  refine ⟨u * h + 2^N * K, ?_, ?_⟩
  · have e1 := neg_abs_le (u * h)
    have e2 := abs_nonneg (h * w)
    omega
  · intro m hm
    refine ⟨-(2 * (h * w)) + 18 * K + 18 * m, ?_, ?_⟩
    · have e1 := le_abs_self (h * w)
      have e2 := abs_nonneg (u * h)
      omega
    · linear_combination (2 * h) * huw - hh

theorem realizer_class (W : List Branch) :
    ∃ (r : Int) (N : Nat), 0 < r ∧ r % 2 = 1 ∧
      ∀ t : Int, 0 ≤ t → Realizes (r + 2^N * t) W := by
  induction W with
  | nil => exact ⟨1, 0, by omega, by omega, fun _ _ => trivial⟩
  | cons b bs ih =>
    obtain ⟨r, N, _, hro, hR⟩ := ih
    have step : ∀ (j : Nat) (s c : Int), 0 < s → s % 2 = 1 → c % 2 = 1 →
        (∀ q : Int, 0 ≤ q →
          BranchHolds b (2^(j+1) * q + s) ∧ B (2^(j+1) * q + s) = 18 * q + c) →
        ∃ (r' : Int) (N' : Nat), 0 < r' ∧ r' % 2 = 1 ∧
          ∀ t : Int, 0 ≤ t → Realizes (r' + 2^N' * t) (b :: bs) := by
      intro j s c hs hso hc hstep
      have hP : (0 : Int) < 2^(j+1) := by positivity
      obtain ⟨q0, hq0, hl⟩ := lift (2^(j+1)) s c r N hc hro hP hs
      have hPe : (2 : Int)^(j+1) * q0 = 2 * (2^j * q0) := by ring
      have hpos : (0 : Int) ≤ 2^(j+1) * q0 := mul_nonneg hP.le hq0
      refine ⟨2^(j+1) * q0 + s, j+1+N, by omega, by omega, ?_⟩
      intro m hm
      have e : (2 : Int)^(j+1) * q0 + s + 2^(j+1+N) * m
          = 2^(j+1) * (q0 + 2^N * m) + s := by
        rw [pow_add]; ring
      have hq : 0 ≤ q0 + 2^N * m :=
        add_nonneg hq0 (mul_nonneg (by positivity) hm)
      obtain ⟨hb, hB⟩ := hstep _ hq
      obtain ⟨t, ht, he⟩ := hl m hm
      rw [e]
      exact ⟨hb, by rw [hB, he]; exact hR t ht⟩
    cases b with
    | E =>
      refine step 2 3 7 (by omega) (by omega) (by omega) (fun q hq => ?_)
      have hb : IsE (2^(2+1) * q + 3) := (isE_iff_exists _).2 ⟨q, by norm_num⟩
      refine ⟨hb, ?_⟩
      rw [B_eq_E _ (by omega) hb]
      unfold FluxionalInversion.E; omega
    | F =>
      refine step 3 15 17 (by omega) (by omega) (by omega) (fun q hq => ?_)
      have hb : IsF (2^(3+1) * q + 15) := (isF_iff_exists _).2 ⟨q, by norm_num⟩
      refine ⟨hb, ?_⟩
      rw [B_eq_F _ (by omega) hb]
      unfold FluxionalInversion.F; omega
    | G =>
      refine step 3 13 15 (by omega) (by omega) (by omega) (fun q hq => ?_)
      have hb : IsG (2^(3+1) * q + 13) := (isG_iff_exists _).2 ⟨q, by norm_num⟩
      refine ⟨hb, ?_⟩
      rw [B_eq_G _ (by omega) hb]
      unfold FluxionalInversion.G; omega

/-- Strong FWR form: every finite E/F/G word has realizers above any bound. -/
theorem arbitrarily_large_realizer
    (W : List Branch) (M : Int) :
    ∃ x : Int, M < x ∧ Realizes x W := by
  obtain ⟨r, N, hr, _, hR⟩ := realizer_class W
  refine ⟨r + 2^N * |M|, ?_, hR _ (abs_nonneg M)⟩
  have h2N : (1 : Int) ≤ 2^N := one_le_pow₀ (by norm_num)
  have h1 : |M| ≤ 2^N * |M| := le_mul_of_one_le_left (abs_nonneg M) h2N
  have h2 := le_abs_self M
  omega

theorem finite_word_realizable (W : List Branch) :
    ∃ x : Int, 0 < x ∧ Realizes x W :=
  arbitrarily_large_realizer W 0

end FluxionalInversion
