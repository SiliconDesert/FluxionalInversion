import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas
import FluxionalInversion.Conjectures
import FluxionalInversion.OddPartLemmas

namespace FluxionalInversion

/-- The return map preserves positive odd states. -/
theorem B_preserves_pos_odd
    (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    0 < B x ∧ B x % 2 = 1 := by
  have h1 : T x < 0 := by rw [T_pos_odd x hx hodd]; omega
  obtain ⟨o1, _, n1⟩ := oddPart_sign (T x) (by omega)
  have hA : A x < 0 := n1 h1
  have hAo : A x % 2 = 1 := o1
  have h2 : 0 < T (A x) := by rw [T_neg_odd _ hA hAo]; omega
  obtain ⟨o2, p2, _⟩ := oddPart_sign (T (A x)) (by omega)
  exact ⟨p2 h2, o2⟩

theorem reaches_step (x : Int) : Reaches x (T x) := ⟨1, rfl⟩

theorem reaches_oddPart (y : Int) : Reaches y (oddPart y) := by
  induction h : y.natAbs using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases h0 : y = 0
    · subst h0
      have : oddPart 0 = 0 := by simp [oddPart]
      rw [this]
      exact reaches_refl 0
    by_cases ho : y % 2 = 1
    · rw [oddPart_of_odd y ho]
      exact reaches_refl y
    have he : y % 2 = 0 := by omega
    have hT : T y = y / 2 := T_even y he
    have h2 : y = 2 * (y / 2) := by omega
    have hp : oddPart y = oddPart (y / 2) := by
      conv_lhs => rw [h2]
      exact oddPart_two_mul _
    have r := ih (y / 2).natAbs (by omega) (y / 2) rfl
    rw [hp]
    exact reaches_trans (hT ▸ reaches_step y) r

/-- One accelerated step expands to finitely many genuine T-steps. -/
theorem accelerated_step_reaches (x : Int) : Reaches x (A x) :=
  reaches_trans (reaches_step x) (reaches_oddPart (T x))

/-- A return-map step is genuine T-reachability. -/
theorem return_step_reaches (x : Int) : Reaches x (B x) :=
  reaches_trans (accelerated_step_reaches x) (accelerated_step_reaches (A x))

theorem return_iterate_reaches (n : Nat) (x : Int) : Reaches x (Nat.iterate B n x) := by
  induction n generalizing x with
  | zero => exact reaches_refl x
  | succ n ih => exact reaches_trans (return_step_reaches x) (ih (B x))

theorem iterate_preserves_pos_odd (n : Nat) (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    0 < Nat.iterate B n x ∧ Nat.iterate B n x % 2 = 1 := by
  induction n generalizing x with
  | zero => exact ⟨hx, hodd⟩
  | succ n ih =>
    have h := B_preserves_pos_odd x hx hodd
    exact ih (B x) h.1 h.2

/-- Every nonzero integer reaches a positive odd state. -/
theorem reaches_positive_odd
    (x : Int) (hx : x ≠ 0) :
    ∃ q : Int, 0 < q ∧ q % 2 = 1 ∧ Reaches x q := by
  obtain ⟨ho, hp, hn⟩ := oddPart_sign x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have hy := hn h
    have hT : 0 < T (oddPart x) := by rw [T_neg_odd _ hy ho]; omega
    obtain ⟨o2, p2, _⟩ := oddPart_sign (T (oddPart x)) (by omega)
    exact ⟨A (oddPart x), p2 hT, o2,
      reaches_trans (reaches_oddPart x) (accelerated_step_reaches _)⟩
  · exact ⟨oddPart x, hp h, ho, reaches_oddPart x⟩

/-- Reduced termination under the Fluxional Descent hypothesis. -/
theorem descent_implies_reduced_termination
    (hFDC : FluxionalDescent) :
    ∀ x : Int, 0 < x -> x % 2 = 1 -> ∃ n : Nat, Nat.iterate B n x = 1 := by
  intro x
  induction h : x.natAbs using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    intro hx hodd
    by_cases h1 : x = 1
    · exact ⟨0, h1⟩
    obtain ⟨n, hn⟩ := hFDC x (by omega) hodd
    have hp := iterate_preserves_pos_odd n x hx hodd
    obtain ⟨k, hk⟩ := ih (Nat.iterate B n x).natAbs (by omega) _ rfl hp.1 hp.2
    exact ⟨k + n, by
      show B^[k + n] x = 1
      rw [Function.iterate_add_apply]; exact hk⟩

/-- Headline reduction: FDC suffices for the original reachability conjecture. -/
theorem descent_implies_fluxional_inversion
    (hFDC : FluxionalDescent) :
    FluxionalInversionConjecture := by
  intro x hx
  obtain ⟨q, hq, ho, hr⟩ := reaches_positive_odd x hx
  obtain ⟨n, hn⟩ := descent_implies_reduced_termination hFDC q hq ho
  exact reaches_trans hr (hn ▸ return_iterate_reaches n q)

end FluxionalInversion
