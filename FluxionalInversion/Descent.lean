import Mathlib.Tactic.NormNum
import FluxionalInversion.Reduction
import FluxionalInversion.BranchWords

namespace FluxionalInversion

theorem oddPart_le (y : Int) (hy : 0 < y) : oddPart y ≤ y := by
  obtain ⟨k, hk, _⟩ := oddPartNat_spec y.natAbs (by omega)
  have h : oddPartNat y.natAbs ≤ y.natAbs := by
    conv_rhs => rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  rw [oddPart, Int.sign_eq_one_of_pos hy, one_mul]
  omega

private theorem oddPart_neg' (y : Int) : oddPart (-y) = -oddPart y := by
  simp [oddPart, Int.sign_neg, Int.natAbs_neg]

private theorem B_pos (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    ∃ a : Int, a = oddPart ((9 * x - 1) / 2) ∧ 0 < a ∧ a % 2 = 1 ∧
      B x = oddPart ((1 + a) / 2) := by
  have hT : T x = -((9 * x - 1) / 2) := by rw [T_pos_odd x hx hodd]; omega
  obtain ⟨o, p, _⟩ := oddPart_sign ((9 * x - 1) / 2) (by omega)
  have ha := p (by omega)
  refine ⟨_, rfl, ha, o, ?_⟩
  have hA : A x = -oddPart ((9 * x - 1) / 2) := by rw [A, hT, oddPart_neg']
  rw [B, hA, A, T_neg_odd _ (by omega) (by omega), sub_neg_eq_add]

/-- Off the branches E, F, G, one return step already descends. -/
theorem B_lt_of_not_expanding (x : Int) (hx : 1 < x) (hodd : x % 2 = 1)
    (hE : ¬IsE x) (hF : ¬IsF x) (hG : ¬IsG x) : B x < x := by
  unfold IsE at hE
  unfold IsF at hF
  unfold IsG at hG
  obtain ⟨a, ha, hap, hao, hB⟩ := B_pos x (by omega) hodd
  have hb := oddPart_le ((1 + a) / 2) (by omega)
  have two : ∀ y z : Int, y = 2 * z → oddPart y = oddPart z := by
    intro y z h; rw [h, oddPart_two_mul]
  have cases : x % 8 = 1 ∨ x % 16 = 5 ∨ x % 16 = 7 := by omega
  rcases cases with h | h | h
  · have e : oddPart ((9 * x - 1) / 2) = oddPart ((9 * x - 1) / 8) := by
      rw [two _ ((9 * x - 1) / 4) (by omega), two ((9 * x - 1) / 4) ((9 * x - 1) / 8) (by omega)]
    have := oddPart_le ((9 * x - 1) / 8) (by omega)
    omega
  · have e : a = (9 * x - 1) / 4 := by
      rw [ha, two _ ((9 * x - 1) / 4) (by omega), oddPart_of_odd _ (by omega)]
    have e2 : oddPart ((1 + a) / 2) = oddPart ((1 + a) / 4) :=
      two _ _ (by omega)
    have := oddPart_le ((1 + a) / 4) (by omega)
    omega
  · have e : a = (9 * x - 1) / 2 := by
      rw [ha, oddPart_of_odd _ (by omega)]
    have e2 : oddPart ((1 + a) / 2) = oddPart ((1 + a) / 8) := by
      rw [two _ ((1 + a) / 4) (by omega), two ((1 + a) / 4) ((1 + a) / 8) (by omega)]
    have := oddPart_le ((1 + a) / 8) (by omega)
    omega

/-- FDC only needs to be proved for starting points on E, F or G. -/
theorem descent_of_expanding
    (h : ∀ x : Int, 1 < x → x % 2 = 1 → (IsE x ∨ IsF x ∨ IsG x) →
      ∃ n : Nat, Nat.iterate B n x < x) : FluxionalDescent := by
  intro x hx hodd
  by_cases hb : IsE x ∨ IsF x ∨ IsG x
  · exact h x hx hodd hb
  · simp only [not_or] at hb
    exact ⟨1, B_lt_of_not_expanding x hx hodd hb.1 hb.2.1 hb.2.2⟩

end FluxionalInversion
