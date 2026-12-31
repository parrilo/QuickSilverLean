import LeanCertificates.Rate1363

/-! Sanity tests: the parser reads real data and the checkers reject corrupted data. -/

namespace Tests

/-! ### Exponent 1.3638061: change one multiplier, probability or step by `10^-30` -/

open Law1363

example : (match law.C with
    | (k, i, c) :: l => ({ law with C := (k, i, c + 1 / 10 ^ 30) :: l } : Cert.Data).ok
    | [] => true) = false := by native_decide

example : ({ law with q := fun k => law.q k + if k = 5 then 1 / 10 ^ 30 else 0 } : Cert.Data).ok
    = false := by native_decide

example : ({ law with h := fun k => law.h k + if k = 7 then 1 / 10 ^ 30 else 0 } : Cert.Data).ok
    = false := by native_decide

/-- Lower one weight of the Laplacian. -/
def spoil : Laplacian.Tri → Laplacian.Tri
  | (a :: w) :: R => ((a - 2 ^ 126) :: w) :: R
  | R => R

example : Laplacian.check law.tri = true := by native_decide
example : Laplacian.check (spoil law.tri) = false := by native_decide
example : ({ law with tri := spoil law.tri } : Cert.Data).ok = false := by native_decide

/-- Work sum of the 368-stop law at another exponent. -/
def workAt (bits : List Bool) : ℚ := ((List.range law.n).map fun i => law.q i *
  ((Rate1363.calls i).map fun k =>
    (Power.upPow Rate1363.U bits ⌈law.a k * Rate1363.U⌉₊ Rate1363.U / Rate1363.U : ℚ)).sum).sum

example : workAt Rate1363.lo ≤ 1 := by native_decide
-- it exceeds one at the exponent 1.36381
example : 1 < workAt (Data.digits 136381 64 (10 ^ 5)) := by native_decide

end Tests
