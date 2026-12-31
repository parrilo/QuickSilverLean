import Mathlib

/-!
# Upper bounds for real powers from integer square roots

`upPow U bs x r` processes binary digits of an exponent. With `a ≤ x/U` it returns an integer
`u` with `(r/U) * a^β' ≤ u/U`, where `β' = expo bs`. Every operation rounds up.
-/

namespace Power

/-- The number `0.b₁b₂b₃…` in binary. -/
def expo : List Bool → ℚ
  | [] => 0
  | b :: bs => ((if b then 1 else 0) + expo bs) / 2

def upPow (U : ℕ) : List Bool → ℕ → ℕ → ℕ
  | [], _, r => r
  | b :: bs, x, r =>
    let y := Nat.sqrt (x * U) + 1
    upPow U bs y (if b then r * y / U + 1 else r)

theorem upPow_sound {U : ℕ} (hU : 0 < U) (bs : List Bool) (a c : ℝ) (x r : ℕ) (ha : 0 < a)
    (hx : a ≤ x / U) (hc0 : 0 ≤ c) (hc : c ≤ r / U) :
    c * a ^ ((expo bs : ℚ) : ℝ) ≤ (upPow U bs x r : ℝ) / U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction bs generalizing a c x r with
  | nil => simpa [expo, upPow] using hc
  | cons b bs ih =>
    set y := Nat.sqrt (x * U) + 1 with hy
    set s := Real.sqrt a with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 ha
    have hsy : s ≤ y / U := by
      rw [hs, Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h1 : (x * U : ℝ) < y * y := by exact_mod_cast Nat.lt_succ_sqrt (x * U)
      have h2 := (le_div_iff₀ hU').1 hx
      nlinarith
    have hpow : a ^ ((expo (b :: bs) : ℚ) : ℝ)
        = (if b then s else 1) * s ^ ((expo bs : ℚ) : ℝ) := by
      have h1 : ((expo (b :: bs) : ℚ) : ℝ)
          = 1 / 2 * ((if b then 1 else 0) + ((expo bs : ℚ) : ℝ)) := by
        cases b <;> simp [expo] <;> ring
      rw [h1, Real.rpow_mul ha.le, ← Real.sqrt_eq_rpow, ← hs, Real.rpow_add hs0]
      cases b <;> simp
    rw [hpow, ← mul_assoc]
    refine ih s (c * if b then s else 1) y _ hs0 hsy (by cases b <;> simp <;> positivity) ?_
    cases b with
    | false => simpa using hc
    | true =>
      simp only [ite_true]
      have h1 : c * s ≤ r / U * (y / U) := mul_le_mul hc hsy hs0.le (by positivity)
      have h2 : (r * y : ℝ) < U * ((r * y / U : ℕ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ (r * y) hU
      rw [le_div_iff₀ hU']
      have h3 : c * s * U ≤ r * y / U := by
        calc c * s * U ≤ r / U * (y / U) * U := by gcongr
          _ = r * y / U := by field_simp
      refine h3.trans ?_
      rw [div_le_iff₀ hU']
      push_cast at h2 ⊢
      linarith

/-- For `a ≤ x/U`, `a ≤ 1` and `expo bs ≤ β`, a certified upper bound on `a^β`. -/
theorem rpow_le {U : ℕ} (hU : 0 < U) (bs : List Bool) {a β : ℝ} {x : ℕ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hx : a ≤ x / U) (hβ : ((expo bs : ℚ) : ℝ) ≤ β) :
    a ^ β ≤ (upPow U bs x U : ℝ) / U := by
  have h := upPow_sound hU bs a 1 x U ha hx zero_le_one
    (by rw [div_self (by exact_mod_cast hU.ne')])
  rw [one_mul] at h
  exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 hβ).trans h

end Power
