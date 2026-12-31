import LeanCertificates.Lower.TabComb
import LeanCertificates.Lower.Couple
import LeanCertificates.Lower.Strong

/-! # The table checker: numerical soundness of one cell -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

theorem perU_sound {y tl th : ℤ} {Y t : ℝ} (hy : 0 < y) (hY : (y : ℝ) ≤ Y * S) (h0 : 0 < y + tl)
    (h1 : (tl : ℝ) ≤ t * S) (h2 : t * S ≤ th) : per Y t * S ≤ perU tab y tl th ∧ 0 < Y + t := by
  have hS := S_pos
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h0' : (0 : ℝ) < y + tl := by exact_mod_cast h0
  have hw : 0 < y + t * S := by linarith
  have hth : (0 : ℝ) < y + th := by linarith
  have hthi : 0 < y + th := by exact_mod_cast hth
  have ey : (y / S + t : ℝ) * S = y + t * S := by field_simp
  have hyS : (y / S : ℝ) ≤ Y := by rw [div_le_iff₀ hS]; exact hY
  have hp : 0 < y / S + t := by
    have : 0 < (y / S + t) * S := by rw [ey]; exact hw
    exact pos_of_mul_pos_left this hS.le
  refine ⟨(mul_le_mul_of_nonneg_right (per_anti (by positivity) hyS hp.le) hS.le).trans ?_, by linarith⟩
  have lg := logU_sound (n := (y + th).toNat) (m := y.toNat) (by omega) (by omega)
  have c1 : (((y + th).toNat : ℕ) : ℝ) = y + th := by
    have : (((y + th).toNat : ℕ) : ℤ) = y + th := Int.toNat_of_nonneg hthi.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have c2 : ((y.toNat : ℕ) : ℝ) = y := by
    have : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  rw [c1, c2] at lg
  unfold per perU
  simp only []
  set L := logU tab (y + th).toNat y.toNat
  have e1 : (y / S + t) / (y / S) = (y + t * S) / y := by field_simp
  rw [e1, sub_mul, mul_right_comm, ey]
  have h3 : (y + t * S) * Real.log ((y + t * S) / y) ≤ (y + t * S) * (L / S) := by
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    rw [le_div_iff₀ hS]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) ?_) hS.le) lg
    gcongr
  have h4 := le_cd ((y + (if 0 ≤ L then th else tl)) * L) (b := S) (by norm_num [S])
  have h5 : (y + t * S) * (L / S) ≤ (((y + (if 0 ≤ L then th else tl)) * L : ℤ) : ℝ) / S := by
    rw [mul_div_assoc']
    refine (div_le_div_iff_of_pos_right hS).2 ?_
    push_cast
    split_ifs with hL
    · have : (0 : ℝ) ≤ L := by exact_mod_cast hL
      gcongr
    · have : (L : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hL).le
      exact mul_le_mul_of_nonpos_right (by linarith) this
  push_cast at h4 h5 ⊢
  linarith

theorem phL_sound {l h : ℤ} {b : ℝ} (hl : 0 < S + l) (h1 : (l : ℝ) ≤ b * S) (h2 : b * S ≤ h) :
    (phL tab l h : ℝ) ≤ per 1 b * S := by
  have hS := S_pos
  have hl' : (0 : ℝ) < S + l := by exact_mod_cast hl
  have hw : 0 < S + b * S := by linarith
  have hb : 0 < 1 + b := by
    have : 0 < (1 + b) * S := by linarith
    exact pos_of_mul_pos_left this hS.le
  have lg := logL_sound (n := (S + l).toNat) (m := 2 ^ 40) (by omega) (by positivity)
  have c1 : (((S + l).toNat : ℕ) : ℝ) = S + l := by
    have : (((S + l).toNat : ℕ) : ℤ) = S + l := Int.toNat_of_nonneg hl.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have c2 : ((2 ^ 40 : ℕ) : ℝ) = S := by norm_num [S]
  rw [c1, c2] at lg
  unfold per phL
  simp only []
  set L := logL tab (S + l).toNat (2 ^ 40)
  rw [div_one, sub_mul, mul_right_comm, show (1 + b) * (S : ℝ) = S + b * S by ring]
  have h3 : (S + b * S) * (L / S) ≤ (S + b * S) * Real.log (1 + b) := by
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    rw [div_le_iff₀ hS]
    refine lg.trans (mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) ?_) hS.le)
    rw [div_le_iff₀ hS]; linarith
  have h4 := fd_le ((S + (if 0 ≤ L then l else h)) * L) (b := S) (by norm_num [S])
  have h5 : (((S + (if 0 ≤ L then l else h)) * L : ℤ) : ℝ) / S ≤ (S + b * S) * (L / S) := by
    rw [mul_div_assoc']
    refine (div_le_div_iff_of_pos_right hS).2 ?_
    push_cast
    split_ifs with hL
    · have : (0 : ℝ) ≤ L := by exact_mod_cast hL
      gcongr
    · have : (L : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hL).le
      exact mul_le_mul_of_nonpos_right (by linarith) this
  push_cast at h4 h5 ⊢
  linarith

/-! ### Real quantities -/

noncomputable def Rr : ℝ := (17 / 10 : ℝ) ^ (-p₀)
noncomputable def Cr (D : Dat) (j : ℕ) : ℝ := (D.c.getD (j % 32) 0 : ℤ) / 2 ^ 16
noncomputable def Fr (D : Dat) (j : ℕ) : ℝ := (D.f.getD j 0 : ℤ) / 2 ^ 16
noncomputable def br (D : Dat) (j : ℕ) : ℝ := Cr D j - 27 / 10 * Rr * Cr D (j / 2) + 17 / 10 * Rr ^ 2 * Cr D (j / 4)
/-- `D(x) = ℓ(x) - (1+s) ℓ(x/s) + s ℓ(x/s²)`. -/
noncomputable def Dr (x : ℝ) : ℝ :=
  Real.log (Hq x) - 27 / 10 * Real.log (Hq (x / (17 / 10))) + 17 / 10 * Real.log (Hq (x / (17 / 10) ^ 2))
/-- Average over the 1024 values of the shared uniform variable. -/
noncomputable def mean (us : List ℕ) (g : ℕ → ℝ) : ℝ := (∑ U ∈ range 1024, g (wdOf us U)) / 1024

/-- The one-step integrand, without the factor `x^(-p)`. -/
noncomputable def Gr (D : Dat) (us : List ℕ) (j : ℕ) (x E : ℝ) : ℝ :=
  Dr x * mean us (Cr D) + mean us (Fr D) - Fr D j - (per (1 - rq x) E + per (ul x) (mean us (br D) - E)
    + per ((D.fr : ℝ) / 1000 * rq x) (br D j - E) - per 1 (br D j))

/-- What must hold of the table independently of the bins. -/
structure Glob (D : Dat) : Prop where
  R : kR.Sound
  c0 : ∀ j, 0 ≤ D.c.getD (j % 32) 0
  b0 : ∀ j < 128, 0 < S + (mkB D j).1

theorem mkB_sound {D : Dat} (h : Glob D) (j : ℕ) :
    ((mkB D j).1 : ℝ) ≤ br D j * S ∧ br D j * S ≤ (mkB D j).2 := by
  have hS := S_pos
  have hS40 : (S : ℝ) = 2 ^ 40 := by norm_num [S]
  have r1 := h.R.w1; have r2 := h.R.w2
  have ex : kR.x = 17 / 10 := by norm_num [kR, Knot.make, Knot.x]
  rw [ex, ← hS40] at r1 r2
  change _ ≤ Rr at r1; change Rr ≤ _ at r2
  have rl0 : (0 : ℝ) ≤ kR.wl / S := by positivity
  have R0 : 0 ≤ Rr := rl0.trans r1
  have ec : ∀ j, ((D.c.getD (j % 32) 0 * 2 ^ 24 : ℤ) : ℝ) = Cr D j * S := fun j => by
    unfold Cr; rw [hS40]; push_cast; ring
  have cy : 0 ≤ Cr D (j / 2) := by unfold Cr; have := h.c0 (j / 2); positivity
  have cz : 0 ≤ Cr D (j / 4) := by unfold Cr; have := h.c0 (j / 4); positivity
  have q1 : (0 : ℤ) < 10 * S := by norm_num [S]
  have q2 : (0 : ℤ) < 10 * S * S := by norm_num [S]
  unfold mkB
  simp only []
  constructor
  · have a1 := le_cd (27 * kR.wh * (D.c.getD (j / 2 % 32) 0 * 2 ^ 24)) q1
    have a2 := fd_le (17 * kR.wl * kR.wl * (D.c.getD (j / 4 % 32) 0 * 2 ^ 24)) q2
    have b1 : 27 / 10 * Rr * Cr D (j / 2) * S ≤ ((27 * kR.wh * (D.c.getD (j / 2 % 32) 0 * 2 ^ 24) : ℤ) : ℝ) / (10 * S : ℤ) := by
      rw [Int.cast_mul, ec]
      calc _ ≤ 27 / 10 * (kR.wh / S) * Cr D (j / 2) * S := by gcongr
        _ = _ := by push_cast; field_simp
    have b2 : ((17 * kR.wl * kR.wl * (D.c.getD (j / 4 % 32) 0 * 2 ^ 24) : ℤ) : ℝ) / (10 * S * S : ℤ)
        ≤ 17 / 10 * Rr ^ 2 * Cr D (j / 4) * S := by
      rw [Int.cast_mul, ec]
      calc _ = 17 / 10 * (kR.wl / S) ^ 2 * Cr D (j / 4) * S := by push_cast; field_simp
        _ ≤ _ := by gcongr
    rw [Int.cast_add, Int.cast_sub, ec]
    unfold br; linarith
  · have a1 := fd_le (27 * kR.wl * (D.c.getD (j / 2 % 32) 0 * 2 ^ 24)) q1
    have a2 := le_cd (17 * kR.wh * kR.wh * (D.c.getD (j / 4 % 32) 0 * 2 ^ 24)) q2
    have b1 : ((27 * kR.wl * (D.c.getD (j / 2 % 32) 0 * 2 ^ 24) : ℤ) : ℝ) / (10 * S : ℤ) ≤ 27 / 10 * Rr * Cr D (j / 2) * S := by
      rw [Int.cast_mul, ec]
      calc _ = 27 / 10 * (kR.wl / S) * Cr D (j / 2) * S := by push_cast; field_simp
        _ ≤ _ := by gcongr
    have b2 : 17 / 10 * Rr ^ 2 * Cr D (j / 4) * S
        ≤ ((17 * kR.wh * kR.wh * (D.c.getD (j / 4 % 32) 0 * 2 ^ 24) : ℤ) : ℝ) / (10 * S * S : ℤ) := by
      rw [Int.cast_mul, ec]
      calc _ ≤ 17 / 10 * (kR.wh / S) ^ 2 * Cr D (j / 4) * S := by gcongr
        _ = _ := by push_cast; field_simp
    rw [Int.cast_add, Int.cast_sub, ec]
    unfold br; linarith

end Lower.Fix
