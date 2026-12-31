import Mathlib

/-!
# Scalar facts used by the seven-bit estimate

The closed form of `-I(p)` at `p = 66783/100000`, and the derivative bound of seven-bit.md §1.
-/

open Real

namespace Lower

noncomputable def pLB : ℝ := 66783 / 100000

/-- `-I(p) < .0236995`, for the closed form in seven-bit.md §3. That the integral
`∫ log(1-u+u²/2) u^(-1-p) du` equals this closed form is not proved here. -/
theorem neg_I_lt : -(2 * π * 2 ^ (-pLB / 2) * cos (3 * π * pLB / 4) / (pLB * sin (π * pLB)))
    < 0.0236995 := by
  have hπ := pi_lt_d4
  have hπ' := pi_gt_d4
  have h1 : (2 : ℝ) ^ (-pLB / 2) ≤ 0.794 := by
    have e : (2 : ℝ) ^ (-pLB / 2) ≤ 2 ^ (-(1 / 3) : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [pLB])
    refine e.trans ?_
    have h3 : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / 2 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num [rpow_neg_one]
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [h3]; norm_num
  have h2 : -cos (3 * π * pLB / 4) ≤ 3 * π / 4 * (pLB - 2 / 3) := by
    have e : 3 * π * pLB / 4 = 3 * π / 4 * (pLB - 2 / 3) + π / 2 := by ring
    rw [e, cos_add_pi_div_two, neg_neg]
    exact sin_le (mul_nonneg (by positivity) (by norm_num [pLB]))
  have h3 : 0.864 ≤ sin (π * pLB) := by
    set x := π * (pLB - 2 / 3) with hx
    have hx0 : 0 ≤ x := mul_nonneg pi_pos.le (by norm_num [pLB])
    have hx1 : x ≤ 0.0037 := by rw [hx, pLB]; linarith
    have e : π * pLB = π - (π / 3 - x) := by rw [hx]; ring
    rw [e, sin_pi_sub, sin_sub, sin_pi_div_three, cos_pi_div_three]
    have h4 := one_sub_sq_div_two_le_cos (x := x)
    have h5 := sin_le hx0
    have h6 : (1.732 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num)
    have h7 : 0.9999 ≤ cos x := by nlinarith
    nlinarith
  have hp : (0 : ℝ) < pLB := by norm_num [pLB]
  have h0 : (0 : ℝ) < 2 ^ (-pLB / 2) := by positivity
  rw [← neg_div, div_lt_iff₀ (by positivity)]
  have h4 : 0 ≤ 3 * π / 4 * (pLB - 2 / 3) := mul_nonneg (by positivity) (by norm_num [pLB])
  calc -(2 * π * 2 ^ (-pLB / 2) * cos (3 * π * pLB / 4))
      = 2 * π * 2 ^ (-pLB / 2) * -cos (3 * π * pLB / 4) := by ring
    _ ≤ 2 * π * 2 ^ (-pLB / 2) * (3 * π / 4 * (pLB - 2 / 3)) := by gcongr
    _ ≤ 2 * 3.1416 * 0.794 * (3 * 3.1416 / 4 * (pLB - 2 / 3)) := by
        have : 0 ≤ pLB - 2 / 3 := by norm_num [pLB]
        gcongr
    _ < 0.0236995 * (pLB * 0.864) := by norm_num [pLB]
    _ ≤ _ := by gcongr

/-- `g'/g ≤ 3 - p + 1/3 < 2.67`, the derivative bound for the restart law. -/
theorem restart_derivative {x : ℝ} (hx : 0 ≤ x) :
    3 - pLB - x + 2 * x * (1 - x) / (1 - x + x ^ 2 / 2) < 2.67 := by
  have hH : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h1 : 2 * x * (1 - x) / (1 - x + x ^ 2 / 2) ≤ x + 1 / 3 := by
    rw [div_le_iff₀ hH]
    nlinarith [mul_nonneg (by linarith : 0 ≤ x + 4 / 5) (sq_nonneg (x - 2 / 5)),
      sq_nonneg (x - 0.4685)]
  have : 3 - pLB + 1 / 3 < 2.67 := by norm_num [pLB]
  linarith

end Lower
