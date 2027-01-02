import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Positivity
import FluxionalInversion.Reduction
import FluxionalInversion.BranchWords

namespace FluxionalInversion

/-- 2-adic valuation of an integer (0 is treated as valuation 0 by Mathlib). -/
private theorem v2_two_pow_mul (a : Nat) (m : Int) (hm : m ≠ 0) :
    padicValInt 2 (2^a * m) = a + padicValInt 2 m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : (2 : Int)^(a+1) * m = 2 * (2^a * m) := by ring
    have hne : (2 : Int)^a * m ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hm
    rw [h1, padicValInt.mul (by norm_num) hne, ih]
    have : padicValInt 2 (2 : Int) = 1 := by
      have := padicValInt.self (p := 2) (by norm_num); simpa using this
    omega

private theorem v2_nine_mul (m : Int) (hm : m ≠ 0) : padicValInt 2 (9 * m) = padicValInt 2 m := by
  rw [padicValInt.mul (by norm_num) hm]
  have : padicValInt 2 (9 : Int) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd; norm_num
  omega

/-- E-branch repeller distance: `v₂(5E(x)+1) = v₂(5x+1) - 2`. -/
theorem E_repeller_distance (x : Int) (hx : 0 < x) (h : IsE x) :
    padicValInt 2 (5 * E x + 1) + 2 = padicValInt 2 (5 * x + 1) := by
  unfold IsE at h
  obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 3 := ⟨x / 8, by omega⟩
  have hq0 : 0 ≤ q := by omega
  have h1 : 5 * x + 1 = 2^3 * (5 * q + 2) := by rw [hq]; ring
  have h2 : 5 * E x + 1 = 2^1 * (9 * (5 * q + 2)) := by
    have : E x = 18 * q + 7 := by unfold FluxionalInversion.E; omega
    rw [this]; ring
  have hm : 5 * q + 2 ≠ 0 := by omega
  rw [h1, h2, v2_two_pow_mul _ _ hm, v2_two_pow_mul _ _ (mul_ne_zero (by norm_num) hm),
    v2_nine_mul _ hm]
  omega

/-- F-branch repeller distance: `v₂(F(x)+1) = v₂(x+1) - 3`. -/
theorem F_repeller_distance (x : Int) (hx : 0 < x) (h : IsF x) :
    padicValInt 2 (F x + 1) + 3 = padicValInt 2 (x + 1) := by
  unfold IsF at h
  obtain ⟨q, hq⟩ : ∃ q, x = 16 * q + 15 := ⟨x / 16, by omega⟩
  have hq0 : 0 ≤ q := by omega
  have h1 : x + 1 = 2^4 * (q + 1) := by rw [hq]; ring
  have h2 : F x + 1 = 2^1 * (9 * (q + 1)) := by
    have : F x = 18 * q + 17 := by unfold FluxionalInversion.F; omega
    rw [this]; ring
  have hm : q + 1 ≠ 0 := by omega
  rw [h1, h2, v2_two_pow_mul _ _ hm, v2_two_pow_mul _ _ (mul_ne_zero (by norm_num) hm),
    v2_nine_mul _ hm]
  omega

/-- G-branch repeller distance: `v₂(G(x)+3) = v₂(x+3) - 3`. -/
theorem G_repeller_distance (x : Int) (hx : 0 < x) (h : IsG x) :
    padicValInt 2 (G x + 3) + 3 = padicValInt 2 (x + 3) := by
  unfold IsG at h
  obtain ⟨q, hq⟩ : ∃ q, x = 16 * q + 13 := ⟨x / 16, by omega⟩
  have hq0 : 0 ≤ q := by omega
  have h1 : x + 3 = 2^4 * (q + 1) := by rw [hq]; ring
  have h2 : G x + 3 = 2^1 * (9 * (q + 1)) := by
    have : G x = 18 * q + 15 := by unfold FluxionalInversion.G; omega
    rw [this]; ring
  have hm : q + 1 ≠ 0 := by omega
  rw [h1, h2, v2_two_pow_mul _ _ hm, v2_two_pow_mul _ _ (mul_ne_zero (by norm_num) hm),
    v2_nine_mul _ hm]
  omega

private theorem isE_iff_val (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    IsE x ↔ 3 ≤ padicValInt 2 (5 * x + 1) := by
  have hne : 5 * x + 1 ≠ 0 := by omega
  have hd := padicValInt_dvd_iff (p := 2) 3 (5 * x + 1)
  unfold IsE
  constructor
  · intro h
    have : (2 : Int)^3 ∣ 5 * x + 1 := by norm_num; omega
    have := hd.1 this
    omega
  · intro h
    have := hd.2 (Or.inr h)
    norm_num at this
    omega

private theorem E_pos_odd (x : Int) (hx : 0 < x) (h : IsE x) :
    0 < E x ∧ E x % 2 = 1 := by
  unfold IsE at h; unfold FluxionalInversion.E; omega

/-- E-run law: the first `r` steps of the orbit are all on branch E exactly when
`2r + 1 ≤ v₂(5x+1)`. In particular the E-run length is `⌊(v₂(5x+1) - 1)/2⌋`. -/
theorem E_run_law (r : Nat) (x : Int) (hx : 0 < x) (hodd : x % 2 = 1) :
    (∀ j, j < r → IsE (E^[j] x)) ↔ 2 * r + 1 ≤ padicValInt 2 (5 * x + 1) := by
  induction r generalizing x with
  | zero =>
    have h1 : padicValInt 2 (5 * x + 1) ≥ 1 := by
      have hd := padicValInt_dvd_iff (p := 2) 1 (5 * x + 1)
      have := hd.1 (by norm_num; omega); omega
    exact ⟨fun _ => by omega, fun _ j hj => by omega⟩
  | succ r ih =>
    constructor
    · intro h
      have h0 : IsE x := h 0 (by omega)
      have hv := (isE_iff_val x hx hodd).1 h0
      obtain ⟨hp, ho⟩ := E_pos_odd x hx h0
      have h2 := (ih (E x) hp ho).1 (fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      have := E_repeller_distance x hx h0
      omega
    · intro h
      have hv : 3 ≤ padicValInt 2 (5 * x + 1) := by omega
      have h0 := (isE_iff_val x hx hodd).2 hv
      obtain ⟨hp, ho⟩ := E_pos_odd x hx h0
      have hd := E_repeller_distance x hx h0
      have h2 := (ih (E x) hp ho).2 (by omega)
      intro j hj
      cases j with
      | zero => exact h0
      | succ j => rw [Function.iterate_succ_apply]; exact h2 j (by omega)

end FluxionalInversion
