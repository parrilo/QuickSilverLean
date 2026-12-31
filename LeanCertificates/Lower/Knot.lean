import LeanCertificates.Lower.Fixed
import LeanCertificates.Lower.Mass

/-! # Verified enclosures at a rational point -/

open Finset

namespace Lower.Fix

/-- A point `x = n / m` with enclosures `ql/2^e ≤ exp (-x) ≤ qh/2^e` and
`wl/2^40 ≤ x^(-p) ≤ wh/2^40`, `p = 66783/100000`. -/
structure Knot where
  n : ℕ
  m : ℕ
  e : ℕ
  ql : ℕ
  qh : ℕ
  wl : ℕ
  wh : ℕ

namespace Knot

/-- Unverified guesses. -/
def make (n m : ℕ) : Knot :=
  let x := n.toFloat / m.toFloat
  let t := x * 1.4426950408889634
  let e := t.floor.toUInt64.toNat
  let q := Float.exp2 (52 - (t - t.floor))
  let w := Float.exp (-0.66783 * Float.log x) * 1099511627776
  let a := 3e-9 * (1 + x)
  { n, m, e := e + 52
    ql := (q * (1 - a)).toUInt64.toNat, qh := (q * (1 + a)).toUInt64.toNat + 1
    wl := (w * (1 - 1e-8)).toUInt64.toNat - 1, wh := (w * (1 + 1e-8)).toUInt64.toNat + 1 }

def ok (A : Array ℤ) (k : Knot) : Bool :=
  let L := logU A k.n k.m; let L' := logL A k.n k.m
  0 < k.n && 0 < k.m && 0 < k.ql && 0 < k.qh && 0 < k.wl && 0 < k.wh
  && logU A k.ql (2 ^ k.e) * k.m ≤ -(k.n * S) && -(k.n * S) ≤ logL A k.qh (2 ^ k.e) * k.m
  && logU A k.wl (2 ^ 40) * 100000 ≤ -66783 * L && -66783 * L' ≤ logL A k.wh (2 ^ 40) * 100000

noncomputable def x (k : Knot) : ℝ := (k.n : ℝ) / k.m

structure Sound (k : Knot) : Prop where
  n0 : 0 < k.n
  m0 : 0 < k.m
  q1 : (k.ql : ℝ) / 2 ^ k.e ≤ Real.exp (-k.x)
  q2 : Real.exp (-k.x) ≤ (k.qh : ℝ) / 2 ^ k.e
  w1 : (k.wl : ℝ) / 2 ^ 40 ≤ k.x ^ (-(66783 / 100000) : ℝ)
  w2 : k.x ^ (-(66783 / 100000) : ℝ) ≤ (k.wh : ℝ) / 2 ^ 40

theorem aux1 {a U L X s : ℝ} (h1 : a ≤ U) (h2 : U * 100000 ≤ -66783 * L) (h3 : X * s ≤ L) :
    a ≤ X * -(66783 / 100000) * s := by linarith

theorem aux2 {a U L X s : ℝ} (h1 : U ≤ a) (h2 : -66783 * L ≤ U * 100000) (h3 : L ≤ X * s) :
    X * -(66783 / 100000) * s ≤ a := by linarith

theorem ok_sound {k : Knot} (h : k.ok tab = true) : k.Sound := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hm⟩, h1⟩, h2⟩, h3⟩, h4⟩, a1⟩, a2⟩, a3⟩, a4⟩ := h
  have hS := S_pos
  have hn' : (0 : ℝ) < k.n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < k.m := by exact_mod_cast hm
  have hx : 0 < k.x := div_pos hn' hm'
  have lx1 := logU_sound hn hm
  have lx2 := logL_sound hn hm
  have p1 : (0 : ℝ) < k.ql := by exact_mod_cast h1
  have p2 : (0 : ℝ) < k.qh := by exact_mod_cast h2
  have p3 : (0 : ℝ) < k.wl := by exact_mod_cast h3
  have p4 : (0 : ℝ) < k.wh := by exact_mod_cast h4
  have b1 := logU_sound (n := k.ql) (m := 2 ^ k.e) h1 (by positivity)
  have b2 := logL_sound (n := k.qh) (m := 2 ^ k.e) h2 (by positivity)
  have b3 := logU_sound (n := k.wl) (m := 2 ^ 40) h3 (by positivity)
  have b4 := logL_sound (n := k.wh) (m := 2 ^ 40) h4 (by positivity)
  have a1' : (logU tab k.ql (2 ^ k.e) : ℝ) * k.m ≤ -(k.n * S) := by exact_mod_cast a1
  have a2' : -(k.n * S : ℝ) ≤ (logL tab k.qh (2 ^ k.e) : ℝ) * k.m := by exact_mod_cast a2
  have a3' : (logU tab k.wl (2 ^ 40) : ℝ) * 100000 ≤ -66783 * logU tab k.n k.m := by exact_mod_cast a3
  have a4' : (-66783 * logL tab k.n k.m : ℝ) ≤ logL tab k.wh (2 ^ 40) * 100000 := by exact_mod_cast a4
  simp only [Nat.cast_pow, Nat.cast_ofNat] at b1 b2 b3 b4
  have hxS : k.x * S * k.m = k.n * S := by unfold Knot.x; field_simp
  refine ⟨hn, hm, ?_, ?_, ?_, ?_⟩
  · rw [← Real.log_le_iff_le_exp (by positivity)]
    refine le_of_mul_le_mul_right ?_ (mul_pos hS hm')
    have := mul_le_mul_of_nonneg_right b1 hm'.le
    linarith
  · rw [← Real.le_log_iff_exp_le (by positivity)]
    refine le_of_mul_le_mul_right ?_ (mul_pos hS hm')
    have := mul_le_mul_of_nonneg_right b2 hm'.le
    linarith
  · rw [Real.rpow_def_of_pos hx, ← Real.log_le_iff_le_exp (by positivity)]
    refine le_of_mul_le_mul_right ?_ hS
    exact aux1 b3 a3' lx1
  · rw [Real.rpow_def_of_pos hx, ← Real.le_log_iff_exp_le (by positivity)]
    refine le_of_mul_le_mul_right ?_ hS
    exact aux2 b4 a4' lx2

/-- `2 m² H (n/m)`. -/
def H2 (k : Knot) : ℕ := k.m ^ 2 + ((k.m : ℤ) - k.n).natAbs ^ 2

theorem H2_eq {k : Knot} (hm : 0 < k.m) : (k.H2 : ℝ) = 2 * k.m ^ 2 * Hq k.x := by
  have hm' : (0 : ℝ) < k.m := by exact_mod_cast hm
  have : (((k.m : ℤ) - k.n).natAbs : ℝ) ^ 2 = ((k.m : ℝ) - k.n) ^ 2 := by
    rw [Nat.cast_natAbs]; push_cast; exact sq_abs _
  unfold H2 Hq Knot.x
  push_cast
  rw [this]; field_simp; ring

theorem H2_pos {k : Knot} (hm : 0 < k.m) : 0 < k.H2 := by unfold H2; positivity

/-- Enclosures of `2^40 exp(-x)/H(x)`. -/
def QL (k : Knot) : ℤ := (S * k.ql * (2 * k.m ^ 2) : ℤ) / (2 ^ k.e * k.H2 : ℤ)
def QH (k : Knot) : ℤ := cd (S * k.qh * (2 * k.m ^ 2)) (2 ^ k.e * k.H2)

theorem Q_sound {k : Knot} (h : k.Sound) :
    (k.QL : ℝ) ≤ (1 - rq k.x) * S ∧ (1 - rq k.x) * S ≤ k.QH := by
  have hS := S_pos
  have hH := H2_pos h.m0
  have hH' : (0 : ℝ) < k.H2 := by exact_mod_cast hH
  have hm' : (0 : ℝ) < k.m := by exact_mod_cast h.m0
  have hd : (0 : ℤ) < 2 ^ k.e * k.H2 := by positivity
  have e1 : 1 - rq k.x = Real.exp (-k.x) * (2 * k.m ^ 2 / k.H2) := by
    have := Hq_pos k.x
    rw [one_sub_rq, H2_eq h.m0]; field_simp
  rw [e1]
  constructor
  · refine (fd_le _ hd).trans ?_
    calc _ = (k.ql : ℝ) / 2 ^ k.e * (2 * k.m ^ 2 / k.H2) * S := by push_cast; field_simp
      _ ≤ _ := by gcongr; exact h.q1
  · refine le_trans ?_ (le_cd _ hd)
    calc _ ≤ (k.qh : ℝ) / 2 ^ k.e * (2 * k.m ^ 2 / k.H2) * S := by gcongr; exact h.q2
      _ = _ := by push_cast; field_simp

end Knot

#eval (Knot.make 13 7).ok tab
#eval (Knot.make 13000 7).ok tab
#eval (Knot.make 13 7000).ok tab
#eval { Knot.make 13 7 with ql := (Knot.make 13 7).ql + 10 ^ 7 }.ok tab

end Lower.Fix
