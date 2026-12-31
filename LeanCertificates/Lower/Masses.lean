import LeanCertificates.Lower.Params

/-! # The crossing masses, the restart probability `r` and their ratios -/

open Finset

namespace Lower

noncomputable def Hq (x : ℝ) : ℝ := 1 - x + x ^ 2 / 2
noncomputable def rq (x : ℝ) : ℝ := 1 - Real.exp (-x) / Hq x

theorem Hq_pos (x : ℝ) : 0 < Hq x := by unfold Hq; nlinarith [sq_nonneg (x - 1)]

theorem Ph_self (x : ℝ) : Ph x x = Hq x := by unfold Ph Hq; simp; ring
theorem Ph_zero (x : ℝ) : Ph x 0 = Real.exp (-x) := by unfold Ph; simp

theorem Hq_mul_rq (x : ℝ) : Hq x * rq x = Ph x x - Ph x 0 := by
  rw [Ph_self, Ph_zero, rq]; field_simp [(Hq_pos x).ne']

theorem rq_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rq x := by
  have h := Hq_mul_rq x
  have h1 := Ph_mono x hx
  exact nonneg_of_mul_nonneg_right (by rw [h]; linarith) (Hq_pos x)

theorem rq_pos {x : ℝ} (hx : 0 < x) : 0 < rq x := by
  have h := (Ph_slope (x := x) (a := x / 2) (b := x) (by linarith) (by linarith)).1
  have h1 := Ph_mono x (by linarith : (0 : ℝ) ≤ x / 2)
  have h2 : 0 < (x - x / 2) * (Real.exp (x / 2 - x) * ((x / 2) ^ 2 / 2)) := by
    have : 0 < x - x / 2 := by linarith
    positivity
  exact (mul_pos_iff_of_pos_left (Hq_pos x)).1 (by rw [Hq_mul_rq]; linarith)

theorem rq_le_one {x : ℝ} : rq x ≤ 1 := by
  have := div_pos (Real.exp_pos (-x)) (Hq_pos x); unfold rq; linarith

theorem one_sub_rq (x : ℝ) : 1 - rq x = Real.exp (-x) / Hq x := by unfold rq; ring

/-- A smaller overshoot has at most the cubic share of the mass. -/
theorem mass_shrink {x u a b : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    Ph x (u * b) - Ph x (u * a) ≤ u ^ 3 * (Ph x b - Ph x a) := by
  have hd : ∀ y, HasDerivAt (fun y => u ^ 3 * Ph x y - Ph x (u * y))
      (u ^ 3 * (Real.exp (y - x) * (y ^ 2 / 2)) - Real.exp (u * y - x) * ((u * y) ^ 2 / 2) * (u * 1)) y :=
    fun y => ((Ph_deriv x y).const_mul (u ^ 3)).sub
      ((Ph_deriv x (u * y)).comp y ((hasDerivAt_id y).const_mul u))
  have h : MonotoneOn (fun y => u ^ 3 * Ph x y - Ph x (u * y)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 ≤ y := le_of_lt hy
    have h1 : Real.exp (u * y - x) ≤ Real.exp (y - x) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : 0 ≤ u ^ 3 * y ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have := h (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
  simp only at this
  linarith

/-- Raising the rate inside a cell costs little. -/
theorem mass_rate {x u a b : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-((u - 1) * x)) * (Ph x b - Ph x a) ≤ Ph (u * x) (u * b) - Ph (u * x) (u * a) := by
  have hd : ∀ y, HasDerivAt (fun y => Ph (u * x) (u * y) - Real.exp (-((u - 1) * x)) * Ph x y)
      (Real.exp (u * y - u * x) * ((u * y) ^ 2 / 2) * (u * 1)
        - Real.exp (-((u - 1) * x)) * (Real.exp (y - x) * (y ^ 2 / 2))) y :=
    fun y => ((Ph_deriv (u * x) (u * y)).comp y ((hasDerivAt_id y).const_mul u)).sub
      ((Ph_deriv x y).const_mul _)
  have h : MonotoneOn (fun y => Ph (u * x) (u * y) - Real.exp (-((u - 1) * x)) * Ph x y)
      (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 ≤ y := le_of_lt hy
    have h1 : Real.exp (-((u - 1) * x)) * Real.exp (y - x) ≤ Real.exp (u * y - u * x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have h2 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    have h3 := Real.exp_pos (u * y - u * x)
    have h4 : Real.exp (-((u - 1) * x)) * Real.exp (y - x) ≤ u ^ 3 * Real.exp (u * y - u * x) := by
      nlinarith
    have h5 : 0 ≤ y ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h5]
  have := h (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
  simp only at this
  linarith

theorem Ph_step (x x' y : ℝ) : Ph x' y = Real.exp (-(x' - x)) * Ph x y := by
  unfold Ph
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem rq_deriv (x : ℝ) : HasDerivAt rq (Real.exp (-x) * (x ^ 2 / 2) / Hq x ^ 2) x := by
  have h1 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * -1) x := (hasDerivAt_id x).neg.exp
  have h2 : HasDerivAt Hq (-1 + x) x :=
    (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv (by simp)
  refine ((h1.div h2 (Hq_pos x).ne').const_sub 1).congr_deriv ?_
  rw [← neg_div]; congr 1; unfold Hq; ring

theorem rq_mono : Monotone rq :=
  monotone_of_hasDerivAt_nonneg rq_deriv fun x => by have := Hq_pos x; positivity

theorem rq_le_cube {x : ℝ} (hx : 0 ≤ x) : rq x ≤ x ^ 3 := by
  have h := (Ph_slope (x := x) (a := 0) (b := x) le_rfl hx).2
  rw [← Hq_mul_rq, sub_self, Real.exp_zero, sub_zero, one_mul] at h
  have h1 : 1 / 2 ≤ Hq x := by unfold Hq; nlinarith [sq_nonneg (x - 1)]
  nlinarith [rq_nonneg hx]

/-- Mass at least `e^(-x) x³/6`. -/
theorem mass_low {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) * (x ^ 3 / 6) ≤ Hq x * rq x := by
  have hd : ∀ y, HasDerivAt (fun y => Ph x y - Real.exp (-x) * (y ^ 3 / 6))
      (Real.exp (y - x) * (y ^ 2 / 2) - Real.exp (-x) * (3 * y ^ (3 - 1) * 1 / 6)) y := fun y =>
    (Ph_deriv x y).sub ((((hasDerivAt_id y).pow 3).div_const 6).const_mul _)
  have h : MonotoneOn (fun y => Ph x y - Real.exp (-x) * (y ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    have h1 : Real.exp (-x) ≤ Real.exp (y - x) := Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 hy])
    have h2 : 0 ≤ y ^ 2 / 2 := by positivity
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only at this
  rw [Hq_mul_rq]; norm_num at this ⊢; linarith

/-- Polynomial growth of `r`. -/
theorem rq_growth {x u : ℝ} (hx : 0 < x) (hu : 1 ≤ u) : rq (u * x) ≤ u ^ 6 * rq x := by
  have hd : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y => rq y / y ^ 6)
      ((Real.exp (-y) * (y ^ 2 / 2) / Hq y ^ 2 * y ^ 6 - rq y * (6 * y ^ (6 - 1) * 1)) / (y ^ 6) ^ 2) y :=
    fun y hy => (rq_deriv y).div ((hasDerivAt_id y).pow 6) (pow_ne_zero 6 (ne_of_gt hy))
  have h : AntitoneOn (fun y => rq y / y ^ 6) (Set.Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy0 : 0 < y := interior_subset hy
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h1 := mass_low hy0.le
    have hH := Hq_pos y
    have h2 : 1 / 2 ≤ Hq y := by unfold Hq; nlinarith [sq_nonneg (y - 1)]
    have h3 : Real.exp (-y) * (y ^ 2 / 2) / Hq y ^ 2 * y ≤ 6 * rq y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h4 : 0 ≤ Real.exp (-y) * (y ^ 3 / 6) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hH.le, mul_le_mul_of_nonneg_right h2 h4]
    have h5 : 0 ≤ y ^ 5 := by positivity
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right h3 h5]
  have h1 := h (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by positivity : 0 < u * x)) (by nlinarith)
  simp only at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : 0 < x ^ 6 := by positivity
  have h3 : rq (u * x) * x ^ 6 ≤ (u ^ 6 * rq x) * x ^ 6 := by
    calc _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 h2

end Lower
