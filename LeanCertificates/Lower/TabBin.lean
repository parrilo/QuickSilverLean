import LeanCertificates.Lower.TabCell

/-! # The table checker: soundness of one bin -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

/-- Thresholds of the seven bits read at row `r`, when the old bits are `β`. -/
def uz (e : ℕ) (β : ℤ → Bool) (r : ℤ) : List ℕ := (List.range 7).map fun t : ℕ => pol e (r + (t : ℤ)) (β (r + (t : ℤ)))

theorem uz_len (e : ℕ) (β : ℤ → Bool) (r : ℤ) : (uz e β r).length ≤ 7 := by simp [uz]

theorem thr_eq (e : ℕ) (β : ℤ → Bool) {r : ℕ} (hr : r < 13) :
    thr (plOf e) r (wd β ((r : ℤ) - 9)) = uz e β ((r : ℤ) - 9) := by
  unfold thr uz
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.1 ht
  rw [wd_bit β t ht']
  have h1 : 2 * (r + t) + (if β ((r : ℤ) - 9 + t) then 1 else 0) < 38 := by split_ifs <;> omega
  unfold plOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h1)]
  simp only [Array.getElem_map, Array.getElem_range, Option.getD_some]
  cases β ((r : ℤ) - 9 + t)
  · have a1 : (2 * (r + t) + (if false = true then 1 else 0)) / 2 = r + t := by simp
    have a2 : (2 * (r + t) + (if false = true then 1 else 0)) % 2 = 0 := by simp
    rw [a1, a2]; push_cast; ring_nf
  · have a1 : (2 * (r + t) + (if true = true then 1 else 0)) / 2 = r + t := by simp; omega
    have a2 : (2 * (r + t) + (if true = true then 1 else 0)) % 2 = 1 := by simp
    rw [a1, a2]; push_cast; ring_nf

theorem wd_testBit_sum (β : ℤ → Bool) (r : ℤ) (us : List ℕ) (U : ℕ)
    (h : ∀ t < us.length, (U < us.getD t 0 ↔ β (r + t) = true)) :
    wdOf us U = ∑ t ∈ range us.length, if β (r + t) then 2 ^ t else 0 := by
  induction us generalizing r with
  | nil => simp [wdOf]
  | cons a l ih =>
    have e : wdOf (a :: l) U = 2 * wdOf l U + if U < a then 1 else 0 := rfl
    rw [e, ih (r + 1), List.length_cons, sum_range_succ', mul_sum]
    · congr 1
      · refine sum_congr rfl fun t _ => ?_
        rw [show r + ((t + 1 : ℕ) : ℤ) = r + 1 + t by push_cast; ring]
        split_ifs <;> ring
      · have := h 0 (by simp)
        simp only [List.getD_cons_zero, Nat.cast_zero, add_zero] at this
        simp only [this, Nat.cast_zero, add_zero, pow_zero]
    · intro t ht
      have := h (t + 1) (by simpa using ht)
      rw [List.getD_cons_succ, show r + ((t + 1 : ℕ) : ℤ) = r + 1 + t by push_cast; ring] at this
      exact this

theorem uz_getD (e : ℕ) (β : ℤ → Bool) (r : ℤ) {t : ℕ} (ht : t < 7) :
    (uz e β r).getD t 0 = pol e (r + t) (β (r + t)) := by
  simp [uz, List.getD_eq_getElem?_getD, ht]

/-- Below row `-3` the word does not change. -/
theorem uz_low (e : ℕ) (β : ℤ → Bool) {r : ℤ} (hr : r < -9) {U : ℕ} (hU : U < 1024) :
    wdOf (uz e β r) U = wd β r := by
  rw [wd_testBit_sum β r]
  · simp [uz, wd]
  · intro t ht
    have ht' : t < 7 := by simpa [uz] using ht
    rw [uz_getD e β r ht', pol, ite_eq_left (by omega : r + t < -3)]
    cases β (r + t) <;> simp [hU]

/-- Above row 3 the new word is zero. -/
theorem uz_high (e : ℕ) (β : ℤ → Bool) {r : ℤ} (hr : 3 < r) (U : ℕ) : wdOf (uz e β r) U = 0 := by
  rw [wd_testBit_sum (fun _ => false) r]
  · simp
  · intro t ht
    have ht' : t < 7 := by simpa [uz] using ht
    rw [uz_getD e β r ht', pol, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp

theorem mean_const {us : List ℕ} {g : ℕ → ℝ} {k : ℕ} (h : ∀ U < 1024, wdOf us U = k) : mean us g = g k := by
  unfold mean
  rw [sum_congr rfl fun U hU => by rw [h U (mem_range.1 hU)], sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-! ### Rows below `-9` -/

theorem per_le {y t : ℝ} (hy : 0 < y) (h : 0 < y + t) : per y t ≤ t ^ 2 / y := by
  have := Real.log_le_sub_one_of_pos (div_pos h hy)
  have := mul_le_mul_of_nonneg_left this h.le
  unfold per
  calc _ ≤ (y + t) * ((y + t) / y - 1) - t := by linarith
    _ = _ := by field_simp; ring

theorem per_one_nonneg {t : ℝ} (h : 0 < 1 + t) : 0 ≤ per 1 t := by
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv] at this
  have := mul_le_mul_of_nonneg_left this h.le
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at this
  unfold per; rw [div_one]; linarith

/-- What must hold of the table independently of the bins, further bounds. -/
structure Glob2 (D : Dat) : Prop extends Glob D where
  fr : D.fr = 877
  f0 : D.f.getD 0 0 = 0
  c0' : D.c.getD 0 0 = 0
  c1 : ∀ j, D.c.getD (j % 32) 0 ≤ 2 ^ 14
  b1 : ∀ j < 128, -S ≤ 2 * (mkB D j).1 ∧ 2 * (mkB D j).2 ≤ S

theorem br_bd {D : Dat} (hg : Glob2 D) {j : ℕ} (hj : j < 128) : -(1 / 2) ≤ br D j ∧ br D j ≤ 1 / 2 := by
  have hS := S_pos
  obtain ⟨a, b⟩ := mkB_sound hg.toGlob j
  obtain ⟨c, d⟩ := hg.b1 j hj
  have c' : (-S : ℝ) ≤ 2 * (mkB D j).1 := by exact_mod_cast c
  have d' : (2 * (mkB D j).2 : ℝ) ≤ S := by exact_mod_cast d
  constructor <;> nlinarith

theorem neglog_rq {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    Real.log (Hq y) + y ≤ 2 * y ^ 3 ∧ 0 ≤ Real.log (Hq y) + y := by
  have h1 := one_sub_rq y
  have hr := rq_le_cube hy
  have hr0 := rq_nonneg hy
  have hy3 : y ^ 3 ≤ 1 / 64 := by
    calc y ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hy hy1 3
      _ = _ := by norm_num
  have h2 : 0 < 1 - rq y := by linarith
  have h3 : Real.log (1 - rq y) = -y - Real.log (Hq y) := by
    rw [h1, Real.log_div (Real.exp_pos _).ne' (Hq_pos y).ne', Real.log_exp]
  constructor
  · have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 h2)
    rw [Real.log_inv, h3] at h4
    have h5 : (1 - rq y)⁻¹ - 1 ≤ 2 * y ^ 3 := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h2]; nlinarith
    linarith
  · have h4 := Real.log_le_sub_one_of_pos h2; linarith

theorem Dr_low {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 4) : -(11 / 10 * x ^ 3) ≤ Dr x := by
  have h0 := (neglog_rq hx hx1).2
  have h1 := (neglog_rq (y := x / (17 / 10)) (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)).1
  have h2 := (neglog_rq (y := x / (17 / 10) ^ 2) (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)).2
  have e : (x / (17 / 10)) ^ 3 = x ^ 3 * (1000 / 4913) := by rw [div_pow]; norm_num; ring
  have : 0 ≤ x ^ 3 := by positivity
  unfold Dr
  rw [e] at h1
  have e2 : x - 27 / 10 * (x / (17 / 10)) + 17 / 10 * (x / (17 / 10) ^ 2) = 0 := by ring
  generalize Real.log (Hq x) = a at *
  generalize Real.log (Hq (x / (17 / 10))) = b at *
  generalize Real.log (Hq (x / (17 / 10) ^ 2)) = c at *
  linarith

theorem low_row {D : Dat} (hg : Glob2 D) (e : ℕ) (β : ℤ → Bool) {r : ℤ} (hr : r < -9) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1 / 4) : Pos D (uz e β r) (wd β r) x (br D (wd β r) * (1 - rq x)) ∧
      mean (uz e β r) (br D) - br D (wd β r) * (1 - rq x) ≤ rq x ∧
      -x ^ 3 ≤ Gr D (uz e β r) (wd β r) x (br D (wd β r) * (1 - rq x)) := by
  have hm : ∀ g, mean (uz e β r) g = g (wd β r) := fun g => mean_const fun U hU => uz_low e β hr hU
  unfold Pos Gr
  rw [hm, hm, hm]
  obtain ⟨b0, b1⟩ := br_bd hg (wd_lt β r)
  set b := br D (wd β r)
  have r0 := rq_pos hx
  have r3 := rq_le_cube hx.le
  have x3 : x ^ 3 ≤ 1 / 64 := by
    calc x ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hx.le hx1 3
      _ = _ := by norm_num
  obtain ⟨u0, u1⟩ := ul_bounds hx.le
  have e1 : b - b * (1 - rq x) = b * rq x := by ring
  rw [e1, hg.fr]
  push_cast
  have q0 : 0 < 1 - rq x := by linarith
  have hu : 0 < ul x := by nlinarith
  have hb1 : 0 < 1 + b := by linarith
  have p1 : 0 < 1 - rq x + b * (1 - rq x) := by nlinarith
  have p2 : 0 < ul x + b * rq x := by nlinarith
  have p3 : 0 < 877 / 1000 * rq x + b * rq x := by nlinarith
  refine ⟨⟨p1.le, p2, p3⟩, by nlinarith, ?_⟩
  have c1 : per (1 - rq x) (b * (1 - rq x)) = (1 - rq x) * per 1 b := by
    unfold per
    have : (1 - rq x + b * (1 - rq x)) / (1 - rq x) = (1 + b) / 1 := by field_simp
    rw [this]; ring
  have c2 : per (ul x) (b * rq x) ≤ 35 / 100 * rq x := by
    refine (per_le hu p2).trans ?_
    rw [div_le_iff₀ hu]
    have : b ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_pos r0 r0, mul_le_mul_of_nonneg_left u0 r0.le]
  have c3 : per (877 / 1000 * rq x) (b * rq x) ≤ 3 / 10 * rq x := by
    refine (per_le (by positivity) p3).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : b ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_pos r0 r0]
  have c4 := per_one_nonneg hb1
  have d1 := Dr_low hx.le hx1
  have C0 : 0 ≤ Cr D (wd β r) := by unfold Cr; have := hg.c0 (wd β r); positivity
  have C1 : Cr D (wd β r) ≤ 1 / 4 := by
    unfold Cr; have : ((D.c.getD (wd β r % 32) 0 : ℤ) : ℝ) ≤ 2 ^ 14 := by exact_mod_cast hg.c1 (wd β r)
    rw [div_le_iff₀ (by positivity)]; linarith
  have d2 : -(11 / 40 * x ^ 3) ≤ Dr x * Cr D (wd β r) := by
    have h1 := mul_le_mul_of_nonneg_right d1 C0
    have h2 : x ^ 3 * Cr D (wd β r) ≤ x ^ 3 * (1 / 4) := by gcongr
    linarith
  have d3 : 0 ≤ rq x * per 1 b := mul_nonneg r0.le c4
  rw [c1]
  linarith

/-! ### Rows above 3 -/

theorem mean_zero {D : Dat} (hg : Glob2 D) {us : List ℕ} (h : ∀ U < 1024, wdOf us U = 0) :
    mean us (Cr D) = 0 ∧ mean us (Fr D) = 0 ∧ mean us (br D) = 0 := by
  have c : Cr D 0 = 0 := by simp [Cr, hg.c0']
  refine ⟨by rw [mean_const h, c], by rw [mean_const h]; simp [Fr, hg.f0], ?_⟩
  rw [mean_const h]; unfold br; simp [c]

theorem per_zero (y : ℝ) : per y 0 = 0 := by
  unfold per
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · simp [h]

/-- Enclosures at `s^4`. -/
def kT : Knot := Knot.make (17 ^ 4) (10 ^ 4)

/-- What must hold for the rows above 3: a potential `v` on six-bit states. -/
structure Tail (D : Dat) (v : Array ℤ) : Prop where
  K : kT.Sound
  V0 : 0 < D.fr * (S - kT.QH) / 1000
  pos : ∀ j < 128, 0 < D.fr * (S - kT.QH) / 1000 + (mkB D j).1
  zero : v.getD 0 0 ≤ 0
  step : ∀ j < 128, v.getD (j % 64) 0 ≤ tailG tab D (mkWC tab D) j + rmul (v.getD (j / 2) 0)

theorem rmul_sound {D : Dat} (hg : Glob D) (v : ℤ) : (rmul v : ℝ) ≤ Rr * v := by
  have hS := S_pos
  have hS40 : (S : ℝ) = 2 ^ 40 := by norm_num [S]
  have r1 := hg.R.w1; have r2 := hg.R.w2
  have ex : kR.x = 17 / 10 := by norm_num [kR, Knot.make, Knot.x]
  rw [ex, ← hS40] at r1 r2
  change _ ≤ Rr at r1; change Rr ≤ _ at r2
  unfold rmul
  split_ifs with h
  · refine (fd_le _ (by norm_num [S])).trans ?_
    have h' : (0 : ℝ) ≤ v := by exact_mod_cast h
    push_cast
    calc (v : ℝ) * kR.wl / S = kR.wl / S * v := by ring
      _ ≤ _ := by gcongr
  · refine (fd_le _ (by norm_num [S])).trans ?_
    have h' : (v : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast
    calc (v : ℝ) * kR.wh / S = kR.wh / S * v := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right r2 h'

theorem high_row {D : Dat} (hg : Glob2 D) {v : Array ℤ} (hv : Tail D v) (e : ℕ) (β : ℤ → Bool) {r : ℤ} (hr : 3 < r)
    {x : ℝ} (hx1 : (17 / 10) ^ 4 ≤ x) :
    Pos D (uz e β r) (wd β r) x 0 ∧
      (v.getD (st β r) 0 : ℝ) ≤ Gr D (uz e β r) (wd β r) x 0 * S + Rr * v.getD (st β (r + 1)) 0 := by
  have hS := S_pos
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  obtain ⟨m1, m2, m3⟩ := mean_zero hg fun U _ => uz_high e β hr U
  have hj := wd_lt β r
  unfold Pos Gr
  rw [m1, m2, m3, sub_zero, sub_zero, add_zero, add_zero, per_zero, per_zero]
  have hk : kT.x ≤ x := by
    refine le_trans (le_of_eq ?_) hx1
    norm_num [kT, Knot.make, Knot.x]
  have hV : ((D.fr * (S - kT.QH) / 1000 : ℤ) : ℝ) ≤ (D.fr : ℝ) / 1000 * rq x * S := by
    refine (fd_le _ (by norm_num)).trans ?_
    have h2 := (Knot.Q_sound hv.K).2
    have h3 := rq_mono hk
    have h4 : (S - kT.QH : ℝ) ≤ rq x * S := by
      have := mul_le_mul_of_nonneg_right h3 hS.le
      rw [sub_mul, one_mul] at h2
      linarith
    push_cast
    calc _ ≤ (D.fr : ℝ) * (rq x * S) / 1000 := by gcongr
      _ = _ := by ring
  obtain ⟨b1, b2⟩ := mkB_sound hg.toGlob (wd β r)
  have hV0 := hv.V0
  have hb0 := hg.b0 _ hj
  have hVp := hv.pos _ hj
  have h := hv.step _ hj
  have e1 : tailG tab D (mkWC tab D) (wd β r) = 0 - D.f.getD (wd β r) 0 * 2 ^ 24
      - (perU tab (D.fr * (S - kT.QH) / 1000) (mkB D (wd β r)).1 (mkB D (wd β r)).2
        - phL tab (mkB D (wd β r)).1 (mkB D (wd β r)).2) := by
    simp [tailG, mkWC, Array.getD_eq_getD_getElem?, hj, kT]
  rw [e1] at h
  clear e1
  generalize D.fr * (S - kT.QH) / 1000 = VV at *
  generalize (mkB D (wd β r)).1 = bl at *
  generalize (mkB D (wd β r)).2 = bh at *
  obtain ⟨t1, t2⟩ := perU_sound hV0 hV hVp b1 b2
  have t4 := phL_sound hb0 b1 b2
  refine ⟨⟨by linarith [rq_le_one (x := x)], lt_of_lt_of_le (by have := rq_pos hx; linarith) (ul_bounds hx.le).1, t2⟩, ?_⟩
  rw [wd_mod, wd_div] at h
  have h' : (v.getD (st β r) 0 : ℝ) ≤ ((0 - D.f.getD (wd β r) 0 * 2 ^ 24
      - (perU tab VV bl bh - phL tab bl bh) + rmul (v.getD (st β (r + 1)) 0) : ℤ) : ℝ) := by
    exact_mod_cast h
  have h5 := rmul_sound hg.toGlob (v.getD (st β (r + 1)) 0)
  have f4 : ((D.f.getD (wd β r) 0 : ℤ) : ℝ) * 2 ^ 24 = Fr D (wd β r) * S := by
    unfold Fr; norm_num [S]; ring
  push_cast at h'
  linarith

end Lower.Fix
