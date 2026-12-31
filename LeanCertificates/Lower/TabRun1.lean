import LeanCertificates.Lower.Table

/-! # The table: bins 256 to 511, checked by compiled integer arithmetic -/

namespace Lower.Fix

theorem run1 : totE tab dat (mkWC tab dat) (tailVec tab dat (mkWC tab dat)) 256 256
    = some 7290533164 := by native_decide

end Lower.Fix
