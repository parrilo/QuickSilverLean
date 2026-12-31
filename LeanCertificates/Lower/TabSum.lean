import LeanCertificates.Lower.TabBin

/-! # The table checker: the sum over all rows -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)
local notation "s₀" => (17 / 10 : ℝ)

theorem foldr_min_le (f : ℕ → ℤ) (c : ℤ) (l : List ℕ) : ∀ t ∈ l, l.foldr (fun t a => min a (f t)) c ≤ f t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro t ht
    rw [List.foldr_cons]
    rcases List.mem_cons.1 ht with rfl | h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih t h)

theorem sum_cat (f : ℤ → ℝ) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ r ∈ Ico a b, f r + ∑ r ∈ Ico b c, f r = ∑ r ∈ Ico a c, f r := by
  rw [← sum_union (Ico_disjoint_Ico_consecutive a b c), Ico_union_Ico_eq_Ico h1 h2]

theorem sum_int (f : ℤ → ℝ) (a : ℤ) (n : ℕ) : ∑ r ∈ Ico a (a + n), f r = ∑ i ∈ range n, f (a + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring,
      ← sum_cat f (show a ≤ a + n by omega) (show a + (n : ℤ) ≤ a + n + 1 by omega)]
    congr 1
    rw [show Ico (a + (n : ℤ)) (a + n + 1) = {a + (n : ℤ)} by ext; simp; omega, sum_singleton]

theorem zero_word {β : ℤ → Bool} {H : ℤ} (hβ : ∀ r, H ≤ r → β r = false) {r : ℤ} (hr : H ≤ r) :
    st β r = 0 ∧ wd β r = 0 := by
  constructor
  · unfold st; exact sum_eq_zero fun t _ => by rw [hβ _ (by omega)]; simp
  · unfold wd; exact sum_eq_zero fun t _ => by rw [hβ _ (by omega)]; simp

theorem low_tail {x : ℝ} (hx : 0 < x) (hx1 : x ≤ s₀) (n : ℕ) :
    ∑ i ∈ range n, (x * s₀ ^ (-10 - (i : ℤ))) ^ (-p₀) * (x * s₀ ^ (-10 - (i : ℤ))) ^ 3 ≤ 1 / 40000 := by
  have hq : (s₀ ^ (-1 : ℤ)) ^ (23 / 10 : ℝ) ≤ 3 / 10 := by
    have h1 : ((s₀ ^ (-1 : ℤ)) ^ (23 / 10 : ℝ)) ^ 10 ≤ (3 / 10) ^ 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have hc : (s₀ ^ (-9 : ℤ)) ^ (23 / 10 : ℝ) ≤ 17 / 1000000 := by
    have h1 : ((s₀ ^ (-9 : ℤ)) ^ (23 / 10 : ℝ)) ^ 10 ≤ (17 / 1000000) ^ 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have key : ∀ i : ℕ, (x * s₀ ^ (-10 - (i : ℤ))) ^ (-p₀) * (x * s₀ ^ (-10 - (i : ℤ))) ^ 3
      ≤ 17 / 1000000 * (3 / 10) ^ i := by
    intro i
    set y := x * s₀ ^ (-10 - (i : ℤ)) with hy
    have y0 : 0 < y := by positivity
    have e : s₀ ^ (-9 : ℤ) * (s₀ ^ (-1 : ℤ)) ^ i = s₀ * s₀ ^ (-10 - (i : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num), ← zpow_one_add₀ (by norm_num)]
      congr 1; ring
    have y1 : y ≤ s₀ ^ (-9 : ℤ) * (s₀ ^ (-1 : ℤ)) ^ i := by rw [e, hy]; gcongr
    have y2 : y ≤ 1 := y1.trans (by
      have h1 : (s₀ ^ (-1 : ℤ)) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : s₀ ^ (-9 : ℤ) ≤ 1 := by norm_num
      have h3 : 0 ≤ (s₀ ^ (-1 : ℤ)) ^ i := by positivity
      nlinarith)
    calc y ^ (-p₀) * y ^ 3 = y ^ (3 - p₀) := by
          rw [show (3 - p₀ : ℝ) = -p₀ + ((3 : ℕ) : ℝ) by norm_num, Real.rpow_add y0, Real.rpow_natCast]
      _ ≤ y ^ (23 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_ge y0 y2 (by norm_num)
      _ ≤ (s₀ ^ (-9 : ℤ) * (s₀ ^ (-1 : ℤ)) ^ i) ^ (23 / 10 : ℝ) := Real.rpow_le_rpow y0.le y1 (by norm_num)
      _ = (s₀ ^ (-9 : ℤ)) ^ (23 / 10 : ℝ) * ((s₀ ^ (-1 : ℤ)) ^ (23 / 10 : ℝ)) ^ i := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm (i : ℝ)]
      _ ≤ _ := by gcongr
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [← mul_sum]
  have h1 : ∑ i ∈ range n, (3 / 10 : ℝ) ^ i ≤ 10 / 7 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (3 / 10) ^ n := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  calc _ ≤ 17 / 1000000 * (10 / 7 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

theorem Rr_pow {x : ℝ} (hx : 0 < x) (r : ℤ) :
    (x * s₀ ^ (r + 1)) ^ (-p₀) = Rr * (x * s₀ ^ r) ^ (-p₀) := by
  unfold Rr
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1; rw [zpow_add_one₀ (by norm_num)]; ring

theorem high_sum {D : Dat} (hg : Glob2 D) {v : Array ℤ} (hv : Tail D v) (e : ℕ) (β : ℤ → Bool)
    {x : ℝ} (hx1 : 1 ≤ x) (n : ℕ) :
    (v.getD (st β 4) 0 : ℝ) * (x * s₀ ^ (4 : ℤ)) ^ (-p₀) ≤
      ∑ i ∈ range n, (x * s₀ ^ (4 + (i : ℤ))) ^ (-p₀) * Gr D (uz e β (4 + (i : ℤ))) (wd β (4 + (i : ℤ)))
        (x * s₀ ^ (4 + (i : ℤ))) 0 * S + v.getD (st β (4 + n)) 0 * (x * s₀ ^ (4 + (n : ℤ))) ^ (-p₀) := by
  have hx : 0 < x := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show (4 : ℤ) + ((n + 1 : ℕ) : ℤ) = 4 + n + 1 by push_cast; ring, Rr_pow hx]
    have hle : s₀ ^ 4 ≤ x * s₀ ^ (4 + (n : ℤ)) := by
      rw [← zpow_natCast]
      have : s₀ ^ ((4 : ℕ) : ℤ) ≤ s₀ ^ (4 + (n : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      calc _ ≤ 1 * s₀ ^ (4 + (n : ℤ)) := by rw [one_mul]; exact this
        _ ≤ _ := by gcongr
    have h := (high_row hg hv e β (r := 4 + n) (by omega) hle).2
    have hw : 0 < (x * s₀ ^ (4 + (n : ℤ))) ^ (-p₀) := by positivity
    have := mul_le_mul_of_nonneg_right h hw.le
    linarith

set_option maxHeartbeats 1000000 in
/-- **Soundness of one bin.** -/
theorem bin_all {D : Dat} (hg : Glob2 D) {v : Array ℤ} (hv : Tail D v) {e : ℕ} (he : e < 1024) {m : ℤ}
    (h : binM tab D (mkWC tab D) v e = some m) {x : ℝ} (hx0 : xr e 0 ≤ x) (hx1 : x ≤ xr (e + 1) 0)
    (β : ℤ → Bool) {H : ℤ} (hβ : ∀ r, H ≤ r → β r = false) :
    ∃ E : ℤ → ℝ, (∀ r, Pos D (uz e β r) (wd β r) (x * s₀ ^ r) (E r)) ∧
      (∀ r < -9, mean (uz e β r) (br D) - E r ≤ rq (x * s₀ ^ r)) ∧
      ∀ a b : ℕ, H ≤ 4 + b → (m : ℝ) / S - 1 / 40000 ≤ ∑ r ∈ Ico (-9 - (a : ℤ)) (4 + b),
        (x * s₀ ^ r) ^ (-p₀) * Gr D (uz e β r) (wd β r) (x * s₀ ^ r) (E r) := by
  have hS := S_pos
  have x1 : 1 ≤ x := by
    refine le_trans ?_ hx0; unfold xr
    rw [zpow_zero, mul_one, le_div_iff₀ (by norm_num)]; linarith [(by positivity : (0 : ℝ) ≤ e)]
  have x2 : x ≤ s₀ := by
    refine hx1.trans ?_; unfold xr
    have : ((e + 1 : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast he
    rw [zpow_zero, mul_one, div_le_iff₀ (by norm_num)]; linarith
  have hx : 0 < x := by linarith
  have hin : ∀ r : ℤ, xr e r ≤ x * s₀ ^ r ∧ x * s₀ ^ r ≤ xr (e + 1) r := fun r => by
    unfold xr at hx0 hx1 ⊢; rw [zpow_zero, mul_one] at hx0 hx1
    constructor <;> gcongr
  -- the three ranges
  unfold binM at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨d1, d2⟩ := dpRun_sound β 13 M hM
  simp only [] at h
  split_ifs at h with hk
  rw [Bool.and_eq_true] at hk
  have k0 := Knot.ok_sound hk.1
  have k1 := Knot.ok_sound hk.2
  have cells : ∀ r : ℕ, r < 13 → ∃ E : ℝ, Pos D (uz e β ((r : ℤ) - 9)) (wd β ((r : ℤ) - 9)) (x * s₀ ^ ((r : ℤ) - 9)) E ∧
      ((cell tab D (mkWC tab D) (mkRow tab D e ((r : ℤ) - 9)) (segs (thr (plOf e) r (wd β ((r : ℤ) - 9))) 8 0)
        (wd β ((r : ℤ) - 9))).2 : ℝ) ≤ (x * s₀ ^ ((r : ℤ) - 9)) ^ (-p₀)
          * Gr D (uz e β ((r : ℤ) - 9)) (wd β ((r : ℤ) - 9)) (x * s₀ ^ ((r : ℤ) - 9)) E * S := by
    intro r hr
    obtain ⟨g1, g2⟩ := d1 r hr
    rw [thr_eq e β hr] at g2 ⊢
    exact cell_sound hg.toGlob (by positivity) (mkRow_sound g1 (hin _).1 (hin _).2) _ (uz_len _ _ _) (wd_lt _ _) g2
  choose! E₁ hE₁ hE₂ using cells
  have small : ∀ r : ℤ, r < -9 → x * s₀ ^ r ≤ 1 / 4 := fun r hr => by
    have : s₀ ^ r ≤ s₀ ^ (-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc _ ≤ s₀ * s₀ ^ (-10 : ℤ) := by gcongr
      _ ≤ _ := by norm_num
  let E : ℤ → ℝ := fun r => if r < -9 then br D (wd β r) * (1 - rq (x * s₀ ^ r)) else if r < 4 then E₁ (r + 9).toNat else 0
  have E1 : ∀ r < -9, E r = br D (wd β r) * (1 - rq (x * s₀ ^ r)) := fun r hr => ite_eq_left hr
  have E2 : ∀ i : ℕ, i < 13 → E ((i : ℤ) - 9) = E₁ i := fun i hi => by
    simp only [E]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  have E3 : ∀ r : ℤ, 3 < r → E r = 0 := fun r hr => by
    simp only [E]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have big : ∀ r : ℤ, 3 < r → s₀ ^ 4 ≤ x * s₀ ^ r := fun r hr => by
    have : s₀ ^ ((4 : ℕ) : ℤ) ≤ s₀ ^ r := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    rw [zpow_natCast] at this
    calc _ ≤ 1 * s₀ ^ r := by rw [one_mul]; exact this
      _ ≤ _ := by gcongr
  refine ⟨E, fun r => ?_, fun r hr => ?_, fun a b hb => ?_⟩
  · rcases lt_or_ge r (-9) with h1 | h1
    · rw [E1 r h1]; exact (low_row hg e β h1 (by positivity) (small r h1)).1
    rcases lt_or_ge r 4 with h2 | h2
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r + 9 by omega)
      have hr : r = (i : ℤ) - 9 := by omega
      subst hr
      rw [E2 i (by omega)]; exact hE₁ i (by omega)
    · rw [E3 r (by omega)]; exact (high_row hg hv e β (by omega) (big r (by omega))).1
  · rw [E1 r hr]; exact (low_row hg e β hr (by positivity) (small r hr)).2.1
  · set f : ℤ → ℝ := fun r => (x * s₀ ^ r) ^ (-p₀) * Gr D (uz e β r) (wd β r) (x * s₀ ^ r) (E r) with hf
    have s1 : -(1 / 40000) ≤ ∑ r ∈ Ico (-9 - (a : ℤ)) (-9), f r := by
      have h1 := low_tail hx x2 a
      have h2 : ∑ r ∈ Ico (-9 - (a : ℤ)) (-9), f r = ∑ i ∈ range a, f (-10 - (i : ℤ)) := by
        rw [show (-9 : ℤ) = -9 - (a : ℤ) + a by ring, show -9 - (a : ℤ) + a - (a : ℤ) = -9 - a by ring, sum_int,
          ← sum_range_reflect]
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        congr 1; push_cast [Nat.cast_sub (by omega : i ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a)]; ring
      rw [h2]
      refine (neg_le_neg h1).trans ?_
      rw [← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      have h3 := (low_row hg e β (r := -10 - (i : ℤ)) (by omega) (by positivity) (small (-10 - (i : ℤ)) (by omega))).2.2
      simp only [hf]
      rw [E1 (-10 - (i : ℤ)) (by omega), ← mul_neg]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have s2 : (M.getD (st β 4) 0 : ℝ) ≤ (∑ r ∈ Ico (-9 : ℤ) 4, f r) * S := by
      have h2 : ∑ r ∈ Ico (-9 : ℤ) 4, f r = ∑ i ∈ range 13, f ((i : ℤ) - 9) := by
        have h5 := sum_int f (-9) 13
        have e9 : (-9 : ℤ) + ((13 : ℕ) : ℤ) = 4 := rfl
        rw [e9] at h5
        rw [h5]; exact sum_congr rfl fun i _ => by rw [neg_add_eq_sub]
      rw [h2, sum_mul]
      have h3 : (M.getD (st β (((13 : ℕ) : ℤ) - 9)) 0 : ℝ) ≤ ∑ r ∈ range 13, ((cell tab D (mkWC tab D)
          (mkRow tab D e ((r : ℤ) - 9)) (segs (thr (plOf e) r (wd β ((r : ℤ) - 9))) 8 0) (wd β ((r : ℤ) - 9))).2 : ℝ) := by
        have h4 := (Int.cast_le (R := ℝ)).2 d2
        rw [Int.cast_sum] at h4
        exact h4
      have e9 : ((13 : ℕ) : ℤ) - 9 = 4 := rfl
      rw [e9] at h3
      refine h3.trans (sum_le_sum fun i hi => ?_)
      simp only [hf]
      rw [E2 i (mem_range.1 hi)]
      exact hE₂ i (mem_range.1 hi)
    have s3 : (v.getD (st β 4) 0 : ℝ) * (x * s₀ ^ (4 : ℤ)) ^ (-p₀) ≤ (∑ r ∈ Ico (4 : ℤ) (4 + b), f r) * S := by
      have h1 := high_sum hg hv e β x1 b
      rw [(zero_word hβ hb).1] at h1
      have h2 : (v.getD 0 0 : ℝ) * (x * s₀ ^ (4 + (b : ℤ))) ^ (-p₀) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hv.zero) (by positivity)
      rw [sum_int, sum_mul]
      refine (h1.trans (by linarith)).trans (sum_le_sum (f := fun i : ℕ => (x * s₀ ^ (4 + (i : ℤ))) ^ (-p₀) * Gr D (uz e β (4 + (i : ℤ))) (wd β (4 + (i : ℤ)))
        (x * s₀ ^ (4 + (i : ℤ))) 0 * S) fun i _ => ?_)
      simp only [hf]
      rw [E3 _ (by omega)]
    have s4 : (m : ℝ) ≤ M.getD (st β 4) 0 + v.getD (st β 4) 0 * (x * s₀ ^ (4 : ℤ)) ^ (-p₀) := by
      have h1 := foldr_min_le (fun t => M.getD t 0 + (if 0 ≤ v.getD t 0
        then v.getD t 0 * (Knot.make (kn (e + 1) 4).1 (kn (e + 1) 4).2).wl / S
        else v.getD t 0 * (Knot.make (kn e 4).1 (kn e 4).2).wh / S)) (2 ^ 60) (List.range 64) (st β 4)
          (List.mem_range.2 (st_lt β 4))
      rw [Option.some.inj h] at h1
      have h2 : (m : ℝ) ≤ M.getD (st β 4) 0 + ((if 0 ≤ v.getD (st β 4) 0
        then v.getD (st β 4) 0 * (Knot.make (kn (e + 1) 4).1 (kn (e + 1) 4).2).wl / S
        else v.getD (st β 4) 0 * (Knot.make (kn e 4).1 (kn e 4).2).wh / S : ℤ) : ℝ) := by exact_mod_cast h1
      refine h2.trans (add_le_add le_rfl ?_)
      have x0' : (Knot.make (kn e 4).1 (kn e 4).2).x = xr e 4 := kn_eq e 4
      have x1' : (Knot.make (kn (e + 1) 4).1 (kn (e + 1) 4).2).x = xr (e + 1) 4 := kn_eq (e + 1) 4
      have hS40 : (S : ℝ) = 2 ^ 40 := by norm_num [S]
      have w1 := k1.w1; have w2 := k0.w2
      rw [x1', ← hS40] at w1; rw [x0', ← hS40] at w2
      have w1' := le_trans w1 (Real.rpow_le_rpow_of_nonpos (by positivity) (hin 4).2 (by norm_num : -p₀ ≤ 0))
      have w2' := le_trans (Real.rpow_le_rpow_of_nonpos (xr_pos e 4) (hin 4).1 (by norm_num : -p₀ ≤ 0)) w2
      split_ifs with h0
      · refine (fd_le _ (by norm_num [S])).trans ?_
        have h0' : (0 : ℝ) ≤ v.getD (st β 4) 0 := by exact_mod_cast h0
        push_cast
        rw [mul_div_assoc]; gcongr
      · refine (fd_le _ (by norm_num [S])).trans ?_
        have h0' : (v.getD (st β 4) 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
        push_cast
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left w2' h0'
    rw [← sum_cat f (show -9 - (a : ℤ) ≤ -9 by omega) (show (-9 : ℤ) ≤ 4 + b by omega),
      ← sum_cat f (show (-9 : ℤ) ≤ 4 by omega) (show (4 : ℤ) ≤ 4 + b by omega)]
    have : (m : ℝ) / S ≤ ∑ r ∈ Ico (-9 : ℤ) 4, f r + ∑ r ∈ Ico (4 : ℤ) (4 + b), f r := by
      rw [div_le_iff₀ hS, add_mul]; linarith
    linarith

end Lower.Fix
