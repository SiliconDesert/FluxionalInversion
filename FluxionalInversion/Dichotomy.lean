import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
import FluxionalInversion.Cycles

namespace FluxionalInversion

/-- A non-descending orbit is either eventually periodic (a positive `B`-cycle)
or unbounded. -/
theorem nondescending_dichotomy (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    (∃ i p : Nat, 0 < p ∧ B^[p] (B^[i] x) = B^[i] x) ∨
    (∀ M : Int, ∃ n : Nat, M < B^[n] x) := by
  by_cases hb : ∃ M : Int, ∀ n : Nat, B^[n] x ≤ M
  · left
    obtain ⟨M, hM⟩ := hb
    have hmap : ∀ n : Nat, B^[n] x ∈ Set.Icc (1 : Int) M := fun n =>
      ⟨by have := (iterate_preserves_pos_odd n x hx hodd).1; omega, hM n⟩
    obtain ⟨i, -, j, -, hij, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun n : Nat => B^[n] x) (fun n _ => hmap n) (Set.finite_Icc (1 : Int) M)
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨i, j - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply, show j - i + i = j by omega]; exact heq.symm
    · refine ⟨j, i - j, by omega, ?_⟩
      rw [← Function.iterate_add_apply, show i - j + j = i by omega]; exact heq
  · right
    push_neg at hb
    exact hb

/-- The two remaining ways FDC can fail. -/
theorem not_fdc_cases (h : ¬ FluxionalDescent) :
    ∃ x : Int, 1 < x ∧ x % 2 = 1 ∧ (∀ n, x ≤ B^[n] x) ∧
      ((∃ i p : Nat, 0 < p ∧ B^[p] (B^[i] x) = B^[i] x) ∨
       (∀ M : Int, ∃ n : Nat, M < B^[n] x)) := by
  unfold FluxionalDescent at h
  push_neg at h
  obtain ⟨x, hx, ho, hn⟩ := h
  exact ⟨x, hx, ho, hn, nondescending_dichotomy x (by omega) ho⟩

/-- Least crossing of `9^r < 2^{D_r}`, with all earlier prefixes below it. -/
theorem first_crossing_exists (d : Nat → Nat) (n : Nat) (hn : 0 < n)
    (h : (9 : Int)^n < 2^(sumD d n)) :
    ∃ r : Nat, 0 < r ∧ r ≤ n ∧ (9 : Int)^r < 2^(sumD d r) ∧
      ∀ t, 0 < t → t < r → (2 : Int)^(sumD d t) ≤ 9^t := by
  classical
  have ex : ∃ r : Nat, 0 < r ∧ (9 : Int)^r < 2^(sumD d r) := ⟨n, hn, h⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, Nat.find_min' ex ⟨hn, h⟩,
    (Nat.find_spec ex).2, fun t ht htr => ?_⟩
  by_contra hc
  exact Nat.find_min ex htr ⟨ht, not_le.1 hc⟩

end FluxionalInversion
