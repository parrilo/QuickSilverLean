import LeanCertificates.Upper.Main

/-! Sanity tests for 1.36938: the checks reject corrupted data. Model 437 is used throughout. -/

namespace Rec.UpperTests
open Files

def b := buildFile s437
def E : End := match b.1 with
  | .plain E => E
  | .mix E _ => E
  | .pair P => P.H

example : modelOk labs ptab b.1 b.2.1 b.2.2 v437 = true := by native_decide

/-! ### The certificate: change one multiplier, probability or step by `10^-30` -/

example : E.ok (fun _ => 0) = true := by native_decide

example : (match E.m.U with
    | (i, j, c) :: l => ({ E with m := { E.m with U := (i, j, c + 1 / 10 ^ 30) :: l } } : End).ok
        fun _ => 0
    | [] => true) = false := by native_decide

example : ({ E with G := { E.G with h := fun k => E.G.h k + if k = 7 then 1 / 10 ^ 30 else 0 } } :
    End).ok (fun _ => 0) = false := by native_decide

example : balOk E.G = true ∧
    balOk { E.G with q := fun k => E.G.q k + if k = 5 then 1 / 10 ^ 30 else 0 } = false := by
  native_decide

/-! ### The link and the work rows -/

/-- Lower all weights by one part in `10^4`: they no longer cover visits times size^β. -/
example : modelOk labs ptab b.1 { b.2.1 with WE := b.2.1.WE.map (· * (1 - 1 / 10 ^ 4)) } b.2.2 v437
    = false := by native_decide

/-- Lower the prices of the label `k` by one part in `1000`. -/
def cheap (k : ℕ) : Tab := { ptab with p := ptab.p.modify k fun r => r.map fun x => x * 999 / 1000 }

example : (match b.2.2 with
    | u :: _ => modelOk labs (cheap u.A.k) b.1 b.2.1 b.2.2 v437
    | [] => true) = false := by native_decide

/-- Every model is needed: without the first batch the cover has a gap. -/
example : coverAll labs.t.size ptab.K (covers.drop 5) = false := by native_decide

end Rec.UpperTests

#print axioms Rec.randomized_rate_1_36938
