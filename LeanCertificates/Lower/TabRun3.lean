import LeanCertificates.Lower.Table

/-! # The table: bins 768 to 1023, checked by compiled integer arithmetic -/

namespace Lower.Fix

theorem run3 : totE tab dat (mkWC tab dat) (tailVec tab dat (mkWC tab dat)) 768 256
    = some 5086580605 := by native_decide

end Lower.Fix
