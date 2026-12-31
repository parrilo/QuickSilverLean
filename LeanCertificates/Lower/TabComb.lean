import LeanCertificates.Lower.Table

/-! # The table checker: words, thresholds and dynamic programming -/

open Finset

namespace Lower.Fix

theorem nxt_spec (us : List ℕ) {z : ℕ} (hz : z < 1024) :
    z < nxt us z ∧ nxt us z ≤ 1024 ∧ ∀ U, z ≤ U → U < nxt us z → wdOf us U = wdOf us z := by
  induction us with
  | nil => exact ⟨hz, le_rfl, fun _ _ _ => rfl⟩
  | cons t us ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : nxt (t :: us) z = if z < t then min t (nxt us z) else nxt us z := rfl
    have w : ∀ U, wdOf (t :: us) U = 2 * wdOf us U + if U < t then 1 else 0 := fun _ => rfl
    rw [e]
    split_ifs with h
    · refine ⟨by omega, by omega, fun U a b => ?_⟩
      rw [w, w, h3 U a (by omega), ite_eq_left h, ite_eq_left (by omega : U < t)]
    · refine ⟨h1, h2, fun U a b => ?_⟩
      rw [w, w, h3 U a b, ite_eq_right h, ite_eq_right (by omega : ¬ U < t)]

theorem segs_sum (us : List ℕ) (g : ℕ → ℝ) (n : ℕ) : ∀ z, z ≤ 1024 →
    ((segs us n z).map fun s => (s.2 : ℝ) * g s.1).sum = ∑ U ∈ Ico z 1024, g (wdOf us U) := by
  induction n with
  | zero =>
    intro z hz
    rw [segs, List.map_map, sum_Ico_eq_sum_range, ← List.sum_range_map_eq]
    simp [Function.comp_def]
  | succ n ih =>
    intro z hz
    rw [segs]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := nxt_spec us h
      rw [List.map_cons, List.sum_cons, ih _ h2, ← sum_Ico_consecutive _ h1.le h2]
      congr 1
      rw [sum_congr rfl fun U hU => by rw [h3 U (mem_Ico.1 hU).1 (mem_Ico.1 hU).2], sum_const,
        Nat.card_Ico, nsmul_eq_mul]
    · have : z = 1024 := by omega
      subst this; simp
where
  List.sum_range_map_eq {n : ℕ} {f : ℕ → ℝ} : ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
    list_range_sum n f

/-- The seven-bit word read off a sequence of bits. -/
def wd (β : ℤ → Bool) (i : ℤ) : ℕ := ∑ t ∈ range 7, if β (i + t) then 2 ^ t else 0
/-- The six-bit state. -/
def st (β : ℤ → Bool) (i : ℤ) : ℕ := ∑ t ∈ range 6, if β (i + t) then 2 ^ t else 0

theorem st_lt (β : ℤ → Bool) (i : ℤ) : st β i < 64 := by
  unfold st
  simp only [sum_range_succ, sum_range_zero]
  split_ifs <;> norm_num

theorem wd_eq (β : ℤ → Bool) (i : ℤ) : wd β i = 2 * st β (i + 1) + if β i then 1 else 0 := by
  unfold wd st
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [show i + ((t + 1 : ℕ) : ℤ) = i + 1 + t by push_cast; ring]
    split_ifs <;> ring
  · simp

theorem wd_mod (β : ℤ → Bool) (i : ℤ) : wd β i % 64 = st β i := by
  have h := st_lt β i
  have : wd β i = st β i + 64 * (if β (i + 6) then 1 else 0) := by
    unfold wd st; rw [sum_range_succ]; congr 1; split_ifs <;> simp_all
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem wd_lt (β : ℤ → Bool) (i : ℤ) : wd β i < 128 := by
  have := st_lt β (i + 1); rw [wd_eq]; split_ifs <;> omega

theorem wd_div (β : ℤ → Bool) (i : ℤ) : wd β i / 2 = st β (i + 1) := by
  rw [wd_eq]; split_ifs <;> omega

/-- Bits of the word. -/
theorem wd_bit (β : ℤ → Bool) : ∀ (t : ℕ) (_ : t < 7) (i : ℤ), (wd β i).testBit t = β (i + t) := by
  intro t ht i
  have key : ∀ b : ℕ → Bool, (∑ t ∈ range 7, if b t then 2 ^ t else 0 : ℕ).testBit t = b t := by
    intro b
    simp only [sum_range_succ, sum_range_zero]
    generalize h0 : b 0 = b0; generalize h1 : b 1 = b1; generalize h2 : b 2 = b2
    generalize h3 : b 3 = b3; generalize h4 : b 4 = b4; generalize h5 : b 5 = b5
    generalize h6 : b 6 = b6
    interval_cases t <;> simp only [h0, h1, h2, h3, h4, h5, h6] <;>
      clear h0 h1 h2 h3 h4 h5 h6 <;> revert b0 b1 b2 b3 b4 b5 b6 <;> decide
  exact key fun t => β (i + t)

/-- Reading a word at a coarser scale. -/
theorem wd_shift (β : ℤ → Bool) (i : ℤ) : wd β i / 2 % 32 = wd β (i + 1) % 32 ∧
    wd β i / 4 = wd β (i + 2) % 32 := by
  have h1 := wd_div β i
  have h2 := wd_mod β (i + 1)
  have h3 := wd_div β (i + 1)
  have h4 := wd_mod β (i + 1 + 1)
  have h5 := st_lt β (i + 1)
  rw [show i + 2 = i + 1 + 1 by ring]
  constructor
  · omega
  · omega

/-! ### Dynamic programming -/

theorem dpStep_sound {A : Array ℤ} {dt : Dat} {W : WC} {pl : Array ℕ} {R : Row} {r : ℕ} {M M' : Array ℤ}
    (h : dpStep A dt W pl R r M = some M') (j : ℕ) (hj : j < 128) :
    R.good = true ∧ (cell A dt W R (segs (thr pl r j) 8 0) j).1 = true ∧
      M'.getD (j / 2) 0 ≤ M.getD (j % 64) 0 + (cell A dt W R (segs (thr pl r j) 8 0) j).2 := by
  unfold dpStep at h
  simp only [] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, Array.all_eq_true] at hc
    obtain ⟨hR, hall⟩ := hc
    have hv := hall j (by simpa using hj)
    simp only [Array.getElem_map, Array.getElem_range] at hv
    refine ⟨hR, hv, ?_⟩
    simp only [Option.some.injEq] at h
    rw [← h]
    have gv : ∀ k < 128, ((Array.range 128).map fun j => cell A dt W R (segs (thr pl r j) 8 0) j).getD k (false, 0)
        = cell A dt W R (segs (thr pl r k) 8 0) k := fun k hk => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hk)]; simp
    have hj2 : j / 2 < 64 := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj2)]
    simp only [Array.getElem_map, Array.getElem_range, Option.getD_some]
    rw [gv _ (by omega), gv _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · have e : 2 * (j / 2) = j := by omega
      rw [e]; exact min_le_left _ _
    · have e : 2 * (j / 2) + 1 = j := by omega
      rw [e]; exact min_le_right _ _

theorem dpRun_sound {A : Array ℤ} {dt : Dat} {W : WC} {pl : Array ℕ} {e : ℕ} (β : ℤ → Bool) (n : ℕ) :
    ∀ M, dpRun A dt W pl e n = some M →
      (∀ r < n, (mkRow A dt e ((r : ℤ) - 9)).good = true ∧
        (cell A dt W (mkRow A dt e ((r : ℤ) - 9)) (segs (thr pl r (wd β ((r : ℤ) - 9))) 8 0) (wd β ((r : ℤ) - 9))).1
          = true) ∧
      M.getD (st β ((n : ℤ) - 9)) 0 ≤ ∑ r ∈ range n,
        (cell A dt W (mkRow A dt e ((r : ℤ) - 9)) (segs (thr pl r (wd β ((r : ℤ) - 9))) 8 0) (wd β ((r : ℤ) - 9))).2 := by
  induction n with
  | zero =>
    intro M h
    simp only [dpRun, Option.some.injEq] at h
    refine ⟨by simp, ?_⟩
    rw [← h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using st_lt β _)]
    simp
  | succ n ih =>
    intro M h
    rw [dpRun, Option.bind_eq_some_iff] at h
    obtain ⟨M₀, h0, h1⟩ := h
    obtain ⟨a1, a2⟩ := ih M₀ h0
    obtain ⟨b1, b2, b3⟩ := dpStep_sound h1 (wd β ((n : ℤ) - 9)) (wd_lt _ _)
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h' | rfl
      · exact a1 r h'
      · exact ⟨b1, b2⟩
    · rw [wd_div, wd_mod] at b3
      rw [sum_range_succ, show ((n + 1 : ℕ) : ℤ) - 9 = (n : ℤ) - 9 + 1 by push_cast; ring]
      linarith

end Lower.Fix
