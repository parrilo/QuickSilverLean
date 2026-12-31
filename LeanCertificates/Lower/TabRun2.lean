import LeanCertificates.Lower.Table

/-! # The table: bins 512 to 767, checked by compiled integer arithmetic -/

namespace Lower.Fix

theorem run2 : totE tab dat (mkWC tab dat) (tailVec tab dat (mkWC tab dat)) 512 256
    = some 6411589254 := by native_decide

end Lower.Fix
