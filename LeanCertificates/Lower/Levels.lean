import LeanCertificates.Lower.Quad4

/-! # The three auxiliary integrals, checked

The parameters are `p = 66783/100000`, growth `m = 267/100`, `C₁ = 452/625`, `C₂ = 2273/2000`,
mode levels `lev j / 8192` for `j < 16`, `7208/8192` for all later modes, and the fresh fraction
`877/1000`. The computation is by `native_decide`. -/

namespace Lower.Fix

def lev : List ℕ := [5992, 6792, 7383, 7838, 7967, 7863, 7784, 7722, 7672, 7631, 7597, 7568, 7542, 7521,
  7501, 7484]

/-- Growth constant `C₁`: coefficients `b/(b+m) - 1 + 10⁻⁶`, `b = j+3 < 27`. -/
def co1 : List (ℤ × ℕ) := (List.range 24).map fun (j : ℕ) =>
  (((100 * j + 567 : ℕ) : ℤ) - 267000000, (100 * j + 567) * 1000000)
/-- Growth constant `C₂`: coefficients `b/(b-p) - 27/(27-p)`. -/
def co2 : List (ℤ × ℕ) := (List.range 24).map fun (j : ℕ) =>
  (((100000 * j + 300000) * 2633217 : ℕ) - ((2700000 * (100000 * j + 233217) : ℕ) : ℤ),
    (100000 * j + 233217) * 2633217)
/-- Fresh fraction: coefficients `(7208 - lev j)/8192`. -/
def co3 : List (ℤ × ℕ) := lev.map fun v => (7208 - (v : ℤ), 8192)

def a1 : ℤ × ℕ := (173, 625)
def a2 : ℤ × ℕ := (2700000 * 2000 - 2273 * 2633217, 2633217 * 2000)
def a3 : ℤ × ℕ := (877 * 8192 - 7208 * 1000, 8192000)

theorem check1 : aux tab 768 (768 * 23) a1 co1 (0, 1) = true := by native_decide
theorem check2 : aux tab 768 (768 * 23) a2 co2 (3, 10) = true := by native_decide
theorem check3 : aux tab 768 (768 * 23) a3 co3 (3, 20) = true := by native_decide

/-! Corrupted parameters are rejected: too small `C₁`, too small `C₂`, too large a fresh fraction. -/
example : aux tab 768 (768 * 23) (278, 1000) co1 (0, 1) = false := by native_decide
example : aux tab 768 (768 * 23) (2700000 * 2000 - 2271 * 2633217, 2633217 * 2000) co2 (3, 10) = false := by
  native_decide
example : aux tab 768 (768 * 23) (878 * 8192 - 7208 * 1000, 8192000) co3 (3, 20) = false := by native_decide

end Lower.Fix
