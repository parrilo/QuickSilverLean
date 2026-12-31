import LeanCertificates.Upper.Drive

/-! # Labels and price table of the 1.36938 certificate -/

namespace Rec

def priceText : String := include_str "../../data/upper/prices.txt"
def labs : Labs := readLabs priceText
def ptab : Tab := readTab priceText

theorem labs_ok : labs.ok = true := by native_decide
theorem tab_ok : ptab.Ok := Tab.ok_ok (by native_decide)
theorem labs_pos : 0 < labs.t.size := by native_decide
theorem prices_low : ∀ k < labs.t.size, SC ≤ 2 * ptab.P k (ptab.K - 1) := by native_decide

end Rec
