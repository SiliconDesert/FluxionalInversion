import Mathlib.Tactic.Positivity
import FluxionalInversion.CycleCap
import FluxionalInversion.BranchWords

namespace FluxionalInversion

private theorem exists_s (M : Nat) : ∃ s : Int, 7 ≤ s ∧ s % 2 = 1 ∧ (5 : Int) ∣ 2^(M+3) * s - 1 := by
  induction M with
  | zero => exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  | succ M ih =>
    obtain ⟨s, h7, ho, ⟨c, hc⟩⟩ := ih
    refine ⟨3 * s, by omega, by omega, ⟨6 * c + 1, ?_⟩⟩
    have : (2 : Int)^(M+1+3) * (3 * s) = 6 * (2^(M+3) * s) := by ring
    rw [this]; omega

/-- For every `M`, the E branch has a point whose return value agrees with it mod `2^M`
(a residue fixed by E, coming from the 2-adic fixed point `-1/5`). -/
theorem E_residue_fixed (M : Nat) :
    ∃ x : Int, 3 ≤ x ∧ IsE x ∧ (2 : Int)^M ∣ B x - x := by
  obtain ⟨s, h7, ho, ⟨c, hc⟩⟩ := exists_s M
  have hpow : (2 : Int)^(M+3) = 8 * 2^M := by ring
  have hM : (1 : Int) ≤ 2^M := one_le_pow₀ (by norm_num)
  set w : Int := 2^M * s with hw
  have hw1 : 7 ≤ w := by nlinarith
  have hN : (2 : Int)^(M+3) * s = 8 * w := by rw [hpow, hw]; ring
  rw [hN] at hc
  refine ⟨c, by omega, ?_, ?_⟩
  · unfold IsE; omega
  · have hE : IsE c := by unfold IsE; omega
    rw [B_eq_E c (by omega) hE]
    unfold FluxionalInversion.E
    refine ⟨2 * s, ?_⟩
    have : (9 * c + 1) / 4 = c + 2 * w := by omega
    rw [this, hw]; ring

/-- No multiplicative potential depending only on `x mod 2^M` can make the E-branch
certificate cost `29/12 > 1` strictly contract on every E-point. -/
theorem no_finite_memory_potential (M : Nat) (W : Int → Rat)
    (hpos : ∀ x, 0 < W x)
    (hres : ∀ x y, (2 : Int)^M ∣ x - y → W x = W y) :
    ¬ ∀ x : Int, 3 ≤ x → IsE x → 29 * W (B x) < 12 * W x := by
  intro h
  obtain ⟨x, hx3, hE, hd⟩ := E_residue_fixed M
  have h1 := h x hx3 hE
  have h2 : W (B x) = W x := hres _ _ hd
  have := hpos x
  rw [h2] at h1
  linarith

end FluxionalInversion
