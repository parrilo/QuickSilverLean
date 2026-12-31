import LeanCertificates.Lower.Table

/-! # The table: bins 0 to 255, checked by compiled integer arithmetic -/

namespace Lower.Fix

theorem run0 : totE tab dat (mkWC tab dat) (tailVec tab dat (mkWC tab dat)) 0 256
    = some 7345597030 := by native_decide

end Lower.Fix
