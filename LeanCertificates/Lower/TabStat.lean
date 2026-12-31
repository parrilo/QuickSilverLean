import LeanCertificates.Lower.TabSum

/-! # The table: conditions independent of the bins, and negative tests -/

namespace Lower.Fix

/-- Static conditions on the table, as a computation. -/
def statB (D : Dat) : Bool :=
  let W := mkWC tab D; let v := tailVec tab D W
  kR.ok tab && kT.ok tab && D.fr == 877 && D.f.getD 0 0 == 0 && D.c.getD 0 0 == 0
    && (List.range 32).all (fun j => 0 ≤ D.c.getD j 0 && D.c.getD j 0 ≤ 2 ^ 14)
    && (List.range 128).all (fun j => 0 < S + (mkB D j).1 && -S ≤ 2 * (mkB D j).1 && 2 * (mkB D j).2 ≤ S)
    && 0 < D.fr * (S - kT.QH) / 1000
    && (List.range 128).all (fun j => 0 < D.fr * (S - kT.QH) / 1000 + (mkB D j).1)
    && v.getD 0 0 ≤ 0
    && (List.range 128).all (fun j => v.getD (j % 64) 0 ≤ tailG tab D W j + rmul (v.getD (j / 2) 0))

theorem statB_sound {D : Dat} (h : statB D = true) : Glob2 D ∧ Tail D (tailVec tab D (mkWC tab D)) := by
  simp only [statB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨⟨⟨Knot.ok_sound h1, fun j => (h6 _ (Nat.mod_lt _ (by norm_num))).1, fun j hj => (h7 j hj).1.1⟩, h3, h4, h5,
    fun j => (h6 _ (Nat.mod_lt _ (by norm_num))).2, fun j hj => ⟨(h7 j hj).1.2, (h7 j hj).2⟩⟩,
    ⟨Knot.ok_sound h2, h8, h9, h10, h11⟩⟩

theorem stat : statB dat = true := by native_decide

/-! ### Corrupted tables -/

/-- Change one entry. -/
def bump (a : Array ℤ) (k : ℕ) (d : ℤ) : Array ℤ := a.modify k (· + d)

/-- A nonzero density at the zero word is rejected. -/
theorem neg1 : statB { dat with c := bump cT 0 1 } = false := by native_decide
/-- A nonzero potential at the zero word is rejected. -/
theorem neg2 : statB { dat with f := bump fT 0 1 } = false := by native_decide
/-- A larger fresh fraction is rejected. -/
theorem neg3 : statB { dat with fr := 878 } = false := by native_decide
def bad1 : Dat := { dat with c := bump cT 31 1310 }
def bad2 : Dat := { dat with f := bump fT 1 655 }
def bad3 : Dat := { dat with f := bump fT 64 (-655) }

/-- Increasing the last density by `0.02` leaves no positive coupling: the bin is rejected. -/
theorem neg4 : binE tab bad1 (mkWC tab bad1) (tailVec tab bad1 (mkWC tab bad1)) 0 = none := by native_decide
/-- Changing a potential by `0.01` destroys the value: the first eight bins of the true table give more
than 238 million units, and the corrupted ones less than half of the average that is needed. -/
theorem neg5 : (totE tab dat (mkWC tab dat) (tailVec tab dat (mkWC tab dat)) 0 8).any (238000000 ≤ ·) = true ∧
    (totE tab bad2 (mkWC tab bad2) (tailVec tab bad2 (mkWC tab bad2)) 0 8).any (120000000 ≤ ·) = false ∧
    (totE tab bad3 (mkWC tab bad3) (tailVec tab bad3 (mkWC tab bad3)) 0 8).any (120000000 ≤ ·) = false := by
  native_decide

end Lower.Fix
