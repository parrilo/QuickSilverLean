import LeanCertificates.Lower.FieldGain

/-! # The potential with fields: average over the fields -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

attribute [local irreducible] dat mean

set_option maxHeartbeats 2000000 in
theorem field_step {C θ : ℝ} {N : ℕ} {po : ℤ → Bool → ℕ} (h : Pol C θ N po) (hθ : 1 < θ) (hN : 0 < N)
    (hθN : θ ^ N = 17 / 10) {S : List (ℤ → Bool)} (hS : S ≠ []) {a b Q : ℤ} (hsup : Supp S (a + 9 * N) Q)
    (ha : a ≤ -(12 * N)) (hQ : 4 * N ≤ Q) (hb : Q + N ≤ b)
    {κ π : ℤ → ℤ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {F G : ℤ → ℝ}
    (hF : ∀ q ∈ Ico a b, 0 < F q) (hG : ∀ q ∈ Ico a b, 0 < G q)
    (row : ∀ i ∈ Ico a b, ∑ j ∈ Ico a b, π i j = rq (θ ^ i))
    (col : ∀ j ∈ Ico a b, ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * π i j = (θ ^ j) ^ (-p₀) * rq (θ ^ j))
    (low : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, ul (θ ^ i) * ((θ ^ j) ^ (-p₀) * rq (θ ^ j))
      ≤ π i j * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i))
    (mass : 877 / 1000 * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i) ≤ ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * ul (θ ^ i))
    (hπ : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, π i j ≤ (1 + σ) * κ i j)
    (hGF : ∀ i ∈ Ico a b, (1 - rq (θ ^ i)) * F i + ∑ j ∈ Ico a b, κ i j * F j ≤ G i) :
    ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * pt' N S F q + ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * Real.log (Hq (θ ^ q))
      + (23754 / 1000000 - C * Real.log θ) / Real.log θ
      - σ * (2 / rz) * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i)
      ≤ ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * pt' N (upd po S) (fun q => Hq (θ ^ q) * G q) q := by
  have hρ0 : ∀ q, 0 < rh N S q := fun q => by linarith [(rh_bd N hS q).1]
  have hρ0' : ∀ q, 0 < rh N (upd po S) q := fun q => by linarith [(rh_bd N (upd_ne (po := po) hS) q).1]
  have H := av_mono S fun Z hZ => one_field h hθ hN hθN (fun q hq => hsup Z hZ q (Or.inl hq))
    (fun q hq => hsup Z hZ q (Or.inr hq)) ha hQ hb (ρ := rh N S) (ρ' := rh N (upd po S)) hσ hF hG
    (fun q _ => hρ0 q) (fun q _ => hρ0' q) row col low mass
  set n : ℤ → ℝ := fun q => (θ ^ q) ^ (-p₀) with hn
  have hn0 : ∀ q, 0 < n q := fun q => by simp only [hn]; positivity
  set c : ℤ → ℝ := fun j => ∑ i ∈ Ico a b, n i * (rh N (upd po S) i / G i) *
          (((if i = j then 1 - rq (θ ^ i) else 0) + (1 + σ)⁻¹ * π i j) * F j) with hc
  -- averages of the individual terms
  have t1 : av S (fun Z => ∑ j ∈ Ico a b, n j * ((1 + br dat (wn N Z j)) * (Real.log (F j) - Real.log (rh N S j))))
      = ∑ j ∈ Ico a b, n j * (rh N S j * (Real.log (F j) - Real.log (rh N S j))) := by
    rw [av_sum]; refine sum_congr rfl fun j _ => ?_
    rw [av_mul, av_mul']; rfl
  have t2 : av S (fun Z => ∑ j ∈ Ico a b, n j * (mean (un N po Z j) (br dat) * Real.log (Hq (θ ^ j))))
      = ∑ j ∈ Ico a b, n j * ((rh N (upd po S) j - 1) * Real.log (Hq (θ ^ j))) := by
    rw [av_sum]; refine sum_congr rfl fun j _ => ?_
    rw [av_mul, av_mul', rh_upd, av_add, av_const hS]; ring
  have t3 : av S (fun Z => ∑ j ∈ Ico a b, n j * (Fr dat (wn N Z j) - mean (un N po Z j) (Fr dat)))
      = ∑ j ∈ Ico a b, n j * (Bh N S j - Bh N (upd po S) j) := by
    rw [av_sum]; refine sum_congr rfl fun j _ => ?_
    rw [av_mul, av_sub, Bh_upd]; rfl
  have t4 : av S (fun Z => ∑ i ∈ Ico a b, n i * (1 + mean (un N po Z i) (br dat))) = ∑ i ∈ Ico a b, n i * rh N (upd po S) i := by
    rw [av_sum]; refine sum_congr rfl fun j _ => ?_
    rw [av_mul, rh_upd]
  have t5 : av S (fun Z => ∑ j ∈ Ico a b, (1 + br dat (wn N Z j)) / rh N S j * c j) = ∑ j ∈ Ico a b, c j := by
    rw [av_sum]; refine sum_congr rfl fun j _ => ?_
    have e : ∀ Z, (1 + br dat (wn N Z j)) / rh N S j * c j = c j / rh N S j * (1 + br dat (wn N Z j)) := fun Z => by ring
    simp only [e]
    rw [av_mul]; exact div_mul_cancel₀ _ (hρ0 j).ne'
  have t6 : av S (fun Z => ∑ i ∈ Ico a b, n i * ((1 + mean (un N po Z i) (br dat)) * (Real.log (G i) - Real.log (rh N (upd po S) i))))
      = ∑ i ∈ Ico a b, n i * (rh N (upd po S) i * (Real.log (G i) - Real.log (rh N (upd po S) i))) := by
    rw [av_sum]; refine sum_congr rfl fun j _ => ?_
    rw [av_mul, av_mul', ← rh_upd]
  -- the bracket is nonnegative
  have hbr : ∑ j ∈ Ico a b, c j ≤ ∑ i ∈ Ico a b, n i * rh N (upd po S) i := by
    simp only [hc]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    have k1 : ∑ j ∈ Ico a b, ((if i = j then 1 - rq (θ ^ i) else 0) + (1 + σ)⁻¹ * π i j) * F j ≤ G i := by
      refine le_trans ?_ (hGF i hi)
      have : ∀ j, ((if i = j then 1 - rq (θ ^ i) else 0) + (1 + σ)⁻¹ * π i j) * F j
          = (if i = j then (1 - rq (θ ^ i)) * F j else 0) + (1 + σ)⁻¹ * π i j * F j := fun j => by split_ifs <;> ring
      simp only [this]
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi]
      refine add_le_add le_rfl (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hF j hj).le)
      rw [inv_mul_le_iff₀ (by linarith)]; exact hπ i hi j hj
    have k2 := hG i hi
    calc _ ≤ n i * (rh N (upd po S) i / G i) * G i :=
          mul_le_mul_of_nonneg_left k1 (mul_nonneg (hn0 i).le (div_nonneg (hρ0' i).le k2.le))
      _ = _ := by field_simp
  rw [av_add, av_sub, av_add, av_sub, av_add, av_sub, av_const hS, av_const hS, t1, t2, t3, t4, t5, t6] at H
  have L1 : ∑ q ∈ Ico a b, n q * pt' N S F q = ∑ j ∈ Ico a b, n j * (rh N S j * (Real.log (F j) - Real.log (rh N S j)))
      + ∑ j ∈ Ico a b, n j * Bh N S j := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by unfold pt'; ring
  have L2 : ∑ q ∈ Ico a b, n q * pt' N (upd po S) (fun q => Hq (θ ^ q) * G q) q
      = ∑ i ∈ Ico a b, n i * (rh N (upd po S) i * (Real.log (G i) - Real.log (rh N (upd po S) i)))
        + ∑ j ∈ Ico a b, n j * Bh N (upd po S) j + ∑ j ∈ Ico a b, n j * (rh N (upd po S) j * Real.log (Hq (θ ^ j))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    unfold pt'; rw [Real.log_mul (Hq_pos _).ne' (hG j hj).ne']; ring
  have L3 : ∑ j ∈ Ico a b, n j * ((rh N (upd po S) j - 1) * Real.log (Hq (θ ^ j)))
      = ∑ j ∈ Ico a b, n j * (rh N (upd po S) j * Real.log (Hq (θ ^ j))) - ∑ j ∈ Ico a b, n j * Real.log (Hq (θ ^ j)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have L4 : ∑ j ∈ Ico a b, n j * (Bh N S j - Bh N (upd po S) j)
      = ∑ j ∈ Ico a b, n j * Bh N S j - ∑ j ∈ Ico a b, n j * Bh N (upd po S) j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [L1, L2]
  rw [L3, L4] at H
  linarith

end Lower.Fix
