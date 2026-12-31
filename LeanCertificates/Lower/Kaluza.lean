import LeanCertificates.Lower.Renewal

/-! # How much of a delayed renewal is independent of the delay

Let `B * y = f` with `B` log-convex, `f (n+1) ≥ f n / t`, and let the increments
`G n = f n - f (n-1) / t` grow by a factor at most `1/s`. Then a geometric delay of `y` is
at least an explicit multiple of `f`. With `B̂ t = ∑ B k t ^ k`, the point is the identity
`B̂ t * y = f + D * G` where `B * D = w`, `w k = ∑ j, B (k+j+1) t ^ (j+1)`, and `D ≥ 0`. -/

open Finset PowerSeries

namespace Lower

section
variable {B f : ℕ → ℝ} {s t : ℝ}

noncomputable def wt (B : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ := ∑' j, B (k + j + 1) * t ^ (j + 1)
noncomputable def Bt (B : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, B k * t ^ k
noncomputable def Gt (f : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => f (n + 1) - f n / t
noncomputable def Dt (B : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ := (PowerSeries.mk B)⁻¹ * PowerSeries.mk (wt B t)

theorem ratio_mono (hB : ∀ k, 0 < B k) (hl : ∀ k, B (k + 1) ^ 2 ≤ B k * B (k + 2)) (k j : ℕ) :
    B (k + 1) * B (k + j) ≤ B k * B (k + j + 1) := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    have h1 := hl (k + j)
    have h2 := hB (k + j); have h3 := hB (k + j + 1); have h4 := hB k; have h5 := hB (k + 1)
    rw [show k + (j + 1) = k + j + 1 by ring]
    have : B (k + j) * (B (k + 1) * B (k + j + 1)) ≤ B (k + j) * (B k * B (k + j + 1 + 1)) := by
      calc _ = B (k + 1) * B (k + j) * B (k + j + 1) := by ring
        _ ≤ B k * B (k + j + 1) * B (k + j + 1) := by gcongr
        _ = B k * B (k + j + 1) ^ 2 := by ring
        _ ≤ B k * (B (k + j) * B (k + j + 2)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this h2

variable (hB : ∀ k, 0 < B k) (hl : ∀ k, B (k + 1) ^ 2 ≤ B k * B (k + 2)) (ht : 0 < t)
  (hS : Summable fun k => B k * t ^ k)

include ht hS in
theorem wt_summable (k : ℕ) : Summable fun j => B (k + j + 1) * t ^ (j + 1) := by
  have := (summable_nat_add_iff (k + 1)).2 hS
  refine (this.mul_right (t ^ k)⁻¹).congr fun j => ?_
  rw [show j + (k + 1) = k + j + 1 by ring, show k + j + 1 = k + (j + 1) by ring, pow_add]
  field_simp

include hB ht in
theorem wt_nonneg (k : ℕ) : 0 ≤ wt B t k := tsum_nonneg fun j => by have := hB (k + j + 1); positivity

include ht hS in
theorem wt_succ (k : ℕ) : wt B t (k + 1) = wt B t k / t - B (k + 1) := by
  rw [wt, wt, (wt_summable ht hS k).tsum_eq_zero_add]
  have : ∀ j, B (k + (j + 1) + 1) * t ^ (j + 1 + 1) = t * (B (k + 1 + j + 1) * t ^ (j + 1)) := by
    intro j; rw [show k + (j + 1) + 1 = k + 1 + j + 1 by ring]; ring
  simp only [this, tsum_mul_left]
  field_simp; simp

include hS in
theorem wt_zero : wt B t 0 = Bt B t - B 0 := by
  rw [wt, Bt, hS.tsum_eq_zero_add]; simp

include hB hl ht hS in
theorem wt_ratio (n : ℕ) : B (n + 1) * wt B t n ≤ B n * wt B t (n + 1) := by
  unfold wt
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) ((wt_summable ht hS n).mul_left _)
    ((wt_summable ht hS (n + 1)).mul_left _)
  have := ratio_mono hB hl n (j + 1)
  rw [show n + 1 + j + 1 = n + (j + 1) + 1 by ring, show n + j + 1 = n + (j + 1) by ring,
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right this (by positivity)

include hB in
theorem conv_D (m : ℕ) : ∑ k ∈ range (m + 1), B k * coeff (m - k) (Dt B t) = wt B t m := by
  have h : PowerSeries.mk B * Dt B t = PowerSeries.mk (wt B t) := by
    rw [Dt, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simpa using (hB 0).ne'), one_mul]
  have := congrArg (coeff m) h
  rw [coeff_mul, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa using this

include hB hl ht hS in
theorem D_nonneg (m : ℕ) : 0 ≤ coeff m (Dt B t) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      have := conv_D (t := t) hB 0
      simp only [zero_add, range_one, sum_singleton, Nat.sub_zero] at this
      exact nonneg_of_mul_nonneg_right (this ▸ wt_nonneg hB ht 0) (hB 0)
    | succ m =>
      have h1 := conv_D (t := t) hB (m + 1)
      rw [sum_range_succ', Nat.sub_zero] at h1
      have h2 : B m * ∑ k ∈ range (m + 1), B (k + 1) * coeff (m + 1 - (k + 1)) (Dt B t)
          ≤ B (m + 1) * wt B t m := by
        rw [← conv_D (t := t) hB m, mul_sum, mul_sum]
        refine sum_le_sum fun k hk => ?_
        have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
        have := ratio_mono hB hl k (m - k)
        rw [show k + (m - k) = m by omega] at this
        rw [Nat.add_sub_add_right, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (ih _ (by omega))
      have h3 := wt_ratio hB hl ht hS m
      have h4 : 0 ≤ B m * (B 0 * coeff (m + 1) (Dt B t)) := by
        have : B 0 * coeff (m + 1) (Dt B t) = wt B t (m + 1)
          - ∑ k ∈ range (m + 1), B (k + 1) * coeff (m + 1 - (k + 1)) (Dt B t) := by linarith
        rw [this, mul_sub]; linarith
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h4 (hB m)) (hB 0)

include hB ht hS in
/-- The identity `B̂ t * y = f + D * G`. -/
theorem y_split {y : ℕ → ℝ} (hy : ∀ n, ∑ k ∈ range (n + 1), B k * y (n - k) = f n) (n : ℕ) :
    Bt B t * y n = f n + ∑ k ∈ range (n + 1), coeff k (Dt B t) * Gt f t (n - k) := by
  have e1 : PowerSeries.mk B * PowerSeries.mk y = PowerSeries.mk f := by
    ext n; rw [coeff_mul, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← hy n]; simp
  have e2 : PowerSeries.mk f = PowerSeries.mk (Gt f t) + PowerSeries.C t⁻¹ * (PowerSeries.X * PowerSeries.mk f) := by
    ext n
    cases n with
    | zero => simp [Gt]
    | succ n => simp [Gt, coeff_succ_X_mul, div_eq_inv_mul]
  have e3 : PowerSeries.C (Bt B t) = PowerSeries.mk B + PowerSeries.mk (wt B t) - PowerSeries.C t⁻¹ * (PowerSeries.X * PowerSeries.mk (wt B t)) := by
    ext n
    cases n with
    | zero => simp [wt_zero hS]
    | succ n =>
      simp only [map_sub, map_add, coeff_mk, coeff_C_mul, coeff_succ_X_mul, coeff_C,
        wt_succ ht hS, Nat.succ_ne_zero, ite_false]
      field_simp; ring
  have hD : PowerSeries.mk B * Dt B t = PowerSeries.mk (wt B t) := by
    rw [Dt, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simpa using (hB 0).ne'), one_mul]
  have hne : (PowerSeries.mk B : PowerSeries ℝ) ≠ 0 := fun h => (hB 0).ne' (by simpa using congrArg (coeff 0) h)
  have e4 : PowerSeries.C (Bt B t) * PowerSeries.mk y = PowerSeries.mk f + Dt B t * PowerSeries.mk (Gt f t) := by
    refine mul_left_cancel₀ hne ?_
    calc PowerSeries.mk B * (PowerSeries.C (Bt B t) * PowerSeries.mk y) = PowerSeries.C (Bt B t) * PowerSeries.mk f := by rw [← e1]; ring
      _ = PowerSeries.mk B * PowerSeries.mk f + PowerSeries.mk (wt B t) * (PowerSeries.mk f - PowerSeries.C t⁻¹ * (PowerSeries.X * PowerSeries.mk f)) := by rw [e3]; ring
      _ = PowerSeries.mk B * PowerSeries.mk f + PowerSeries.mk (wt B t) * PowerSeries.mk (Gt f t) := by
          congr 2; rw [sub_eq_iff_eq_add]; exact e2
      _ = _ := by rw [← hD]; ring
  have := congrArg (fun q => PowerSeries.coeff n q) e4; beta_reduce at this
  rw [coeff_C_mul, map_add, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa using this

include hB hl ht hS in
/-- Lower bound for the partial sums of `D k * s ^ k`. -/
theorem D_sum (hs : 0 < s) (hst : s < t) (K : ℕ) :
    Bt B t * (1 - (s / t) ^ (K + 1)) - Bt B s
      ≤ (1 - s / t) * (Bt B s * ∑ k ∈ range (K + 1), coeff k (Dt B t) * s ^ k) := by
  have hSs : Summable fun k => B k * s ^ k :=
    Summable.of_nonneg_of_le (fun k => by have := hB k; positivity)
      (fun k => by have := (hB k).le; gcongr) hS
  have tel : ∀ K, (1 - s / t) * ∑ m ∈ range (K + 1), wt B t m * s ^ m
      = Bt B t - ∑ m ∈ range (K + 1), B m * s ^ m - s ^ (K + 1) * wt B t K / t := by
    intro K; induction K with
    | zero => simp [wt_zero hS]; field_simp
    | succ K ih =>
      rw [sum_range_succ, mul_add, ih, sum_range_succ (fun m => B m * s ^ m) (K + 1), wt_succ ht hS]
      field_simp; ring
  have hw : wt B t K * t ^ K ≤ Bt B t := by
    rw [wt, ← tsum_mul_right, Bt]
    have h1 : Summable fun j => B (K + j + 1) * t ^ (j + 1) * t ^ K := (wt_summable ht hS K).mul_right _
    refine h1.tsum_le_tsum_of_inj (fun j => K + j + 1) (fun a b h => by simpa using h)
      (fun k _ => by have := hB k; positivity) (fun j => le_of_eq ?_) hS
    rw [show K + j + 1 = (j + 1) + K by ring, pow_add]; ring
  have h1 : s ^ (K + 1) * wt B t K / t ≤ Bt B t * (s / t) ^ (K + 1) := by
    calc _ = wt B t K * t ^ K * (s / t) ^ (K + 1) := by rw [div_pow, pow_succ t]; field_simp
      _ ≤ _ := by gcongr
  have h2 : ∑ m ∈ range (K + 1), B m * s ^ m ≤ Bt B s :=
    hSs.sum_le_tsum _ fun k _ => by have := hB k; positivity
  have hD := D_nonneg hB hl ht hS
  have h3 : ∑ m ∈ range (K + 1), wt B t m * s ^ m
      ≤ Bt B s * ∑ k ∈ range (K + 1), coeff k (Dt B t) * s ^ k := by
    have := le_partial_mul (a := fun k => B k * s ^ k) (b := fun k => coeff k (Dt B t) * s ^ k)
      (fun k => by have := hB k; positivity) (fun k => mul_nonneg (hD k) (by positivity)) K
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) (this.trans (mul_le_mul_of_nonneg_right h2
      (sum_nonneg fun k _ => mul_nonneg (hD k) (by positivity))))
    rw [← conv_D (t := t) hB m, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    have : s ^ m = s ^ k * s ^ (m - k) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have h4 : 0 ≤ 1 - s / t := by rw [sub_nonneg, div_le_one ht]; exact hst.le
  have := mul_le_mul_of_nonneg_left h3 h4
  rw [tel K] at this
  linarith

/-- Geometric delay. -/
noncomputable def Ed (a : ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (1 - a) * a ^ k * y (n - k)

theorem Ed_succ (a : ℝ) (y : ℕ → ℝ) (n : ℕ) : Ed a y (n + 1) = (1 - a) * y (n + 1) + a * Ed a y n := by
  unfold Ed
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_add_right]; ring

include ht in
theorem Ed_G {a : ℝ} (n : ℕ) :
    (1 - a * t) * Ed a f n = (1 - a) * f n - a * t * Ed a (Gt f t) n := by
  induction n with
  | zero => simp [Ed, Gt]; ring
  | succ n ih =>
    rw [Ed_succ, Ed_succ]
    simp only [Gt]
    have : a * t * ((1 - a) * (f (n + 1) - f n / t)) = a * (1 - a) * (t * f (n + 1) - f n) := by
      field_simp
    linear_combination a * ih + this

theorem Ed_growth {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (has : a * s ≤ 1)
    (hf : ∀ n, s * f (n + 1) ≤ f n) (n : ℕ) :
    (1 - a) * (1 - (a * s) ^ (n + 1)) * f n ≤ (1 - a * s) * Ed a f n := by
  induction n with
  | zero => simp [Ed]; linarith
  | succ n ih =>
    rw [Ed_succ]
    have h1 := mul_le_mul_of_nonneg_left ih ha.le
    have h4 : 0 ≤ 1 - (a * s) ^ (n + 1) := sub_nonneg.2 (pow_le_one₀ (by positivity) has)
    have h3 : 0 ≤ 1 - a := by linarith
    have h2 := mul_le_mul_of_nonneg_left (hf n) (mul_nonneg (mul_nonneg ha.le h3) h4)
    rw [pow_succ (a * s) (n + 1)]
    linarith

theorem endpoints {α a δ E S g x Bs B : ℝ} (ha : 0 < a) (ha1 : a < 1) (ht : 0 < t)
    (hst : s < t) (hat : a * t < 1) (hδ : 0 ≤ δ) (hBs : 0 < Bs) (hBB : Bs ≤ B) (hS : 0 ≤ S)
    (hg : 0 ≤ g) (hx : 0 ≤ x)
    (h1 : (1 - a * t) * E = (1 - a) * x - a * t * g)
    (h2 : (1 - a) * (1 - δ) * x ≤ (1 - a * s) * E)
    (h3 : B * (1 - δ) - Bs ≤ (1 - s / t) * (Bs * S))
    (c1 : α * B * (1 - a * t) ≤ 1 - a) (c2 : α * Bs * (1 - a * s) ≤ (1 - a) * (1 - 2 * δ)) :
    α * B * x ≤ E + S * g := by
  have hB : 0 < B := hBs.trans_le hBB
  have h1a : 0 < 1 - a := by linarith
  have has : 0 < 1 - a * s := by nlinarith
  rcases le_or_gt (a * t) (S * (1 - a * t)) with h | h
  · refine le_of_mul_le_mul_left ?_ (show 0 < 1 - a * t by linarith)
    have := mul_le_mul_of_nonneg_right c1 hx
    have := mul_nonneg hg (sub_nonneg.2 h)
    linarith
  · refine le_of_mul_le_mul_left ?_ (show 0 < a * t * ((1 - a * s) * Bs) by positivity)
    have e0 : a * t * (E + S * g) = E * (a * t - S * (1 - a * t)) + S * ((1 - a) * x) := by
      linear_combination S * h1
    have k1 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h.le)
    have k2 : (1 - a) * x * (a * t) * ((1 - δ) + S * (1 - s / t))
        ≤ (1 - a * s) * (a * t * (E + S * g)) := by
      rw [e0]
      have e1 : (1 - a) * x * (a * t) * (S * (1 - s / t)) = (1 - a) * x * S * (a * t - a * s) := by
        field_simp
      have : 0 ≤ (1 - a) * x * S * (δ * (1 - a * t)) := by
        have : 0 ≤ 1 - a * t := by linarith
        positivity
      nlinarith
    have k3 := mul_le_mul_of_nonneg_right k2 hBs.le
    have k4 : 0 ≤ (1 - a) * x * (a * t) := by positivity
    have k5 := mul_le_mul_of_nonneg_left h3 k4
    have k6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBB hδ) k4
    have k7 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ a * t * (B * x) by positivity)
    linarith

include hB hl ht hS in
/-- **Delayed renewals dominate the renewal density.** -/
theorem delay_ge {y : ℕ → ℝ} (hy : ∀ n, ∑ k ∈ range (n + 1), B k * y (n - k) = f n)
    (hf0 : ∀ n, 0 ≤ f n) (hs : 0 < s) (hst : s < t)
    (hG0 : ∀ n, 0 ≤ Gt f t n) (hG : ∀ n, s * Gt f t (n + 1) ≤ Gt f t n)
    {α a δ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hat : a * t < 1) {K n : ℕ} (hK : K ≤ n)
    (hδ : (s / t) ^ (K + 1) ≤ δ) (hgr : (1 - a) * (1 - δ) * f n ≤ (1 - a * s) * Ed a f n) (c1 : α * Bt B t * (1 - a * t) ≤ 1 - a)
    (c2 : α * Bt B s * (1 - a * s) ≤ (1 - a) * (1 - 2 * δ)) :
    α * f n ≤ Ed a y n
      + (∑ m ∈ range K, (1 - a) * a ^ (n - m) * Gt f t m) / (B 0 * (1 - s / t)) := by
  have hD := D_nonneg hB hl ht hS
  have h1a : 0 < 1 - a := by linarith
  have hr : s / t < 1 := (div_lt_one ht).2 hst
  have hSs : Summable fun k => B k * s ^ k :=
    Summable.of_nonneg_of_le (fun k => by have := hB k; positivity)
      (fun k => by have := (hB k).le; gcongr) hS
  have hBs : 0 < Bt B s := hSs.tsum_pos (fun k => by have := hB k; positivity) 0 (by simpa using hB 0)
  have hBB : Bt B s ≤ Bt B t := hSs.tsum_le_tsum (fun k => by have := (hB k).le; gcongr) hS
  have hBt := hBs.trans_le hBB
  set S := ∑ k ∈ range (K + 1), coeff k (Dt B t) * s ^ k with hSd
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg (hD k) (by positivity)
  set e := ∑ m ∈ range K, (1 - a) * a ^ (n - m) * Gt f t m with he
  have he0 : 0 ≤ e := sum_nonneg fun m _ => mul_nonneg (by positivity) (hG0 m)
  have hGi : ∀ k m, s ^ k * Gt f t (m + k) ≤ Gt f t m := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      calc s ^ (k + 1) * Gt f t (m + (k + 1)) = s ^ k * (s * Gt f t (m + k + 1)) := by
            rw [pow_succ, add_assoc]; ring
        _ ≤ s ^ k * Gt f t (m + k) := by gcongr; exact hG _
        _ ≤ _ := ih m
  have hDG0 : ∀ m, 0 ≤ ∑ k ∈ range (m + 1), coeff k (Dt B t) * Gt f t (m - k) :=
    fun m => sum_nonneg fun k _ => mul_nonneg (hD k) (hG0 _)
  have hDG : ∀ m, K ≤ m → S * Gt f t m ≤ ∑ k ∈ range (m + 1), coeff k (Dt B t) * Gt f t (m - k) := by
    intro m hm
    rw [hSd, sum_mul]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by omega : K + 1 ≤ m + 1)) fun k _ _ => mul_nonneg (hD k) (hG0 _))
    have hk' : k ≤ K := by simpa [Nat.lt_succ_iff] using hk
    have := hGi k (m - k)
    rw [show m - k + k = m by omega] at this
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (hD k)
  -- delay of the correction
  have hE : S * (Ed a (Gt f t) n - e)
      ≤ Ed a (fun m => ∑ k ∈ range (m + 1), coeff k (Dt B t) * Gt f t (m - k)) n := by
    have r : e = ∑ k ∈ range (n + 1), if n - k < K then (1 - a) * a ^ k * Gt f t (n - k) else 0 := by
      have := sum_range_reflect (fun m => if m < K then (1 - a) * a ^ (n - m) * Gt f t m else 0) (n + 1)
      rw [he, ← sum_filter_of_ne (s := range K) (p := fun m => m < K) (fun m hm _ => mem_range.1 hm)]
      rw [show (range K).filter (fun m => m < K) = (range (n + 1)).filter (fun m => m < K) by
        ext m; simp only [mem_filter, mem_range]; omega, sum_filter, ← this]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
    rw [r, Ed, ← sum_sub_distrib, mul_sum, Ed]
    refine sum_le_sum fun k _ => ?_
    have hc : 0 ≤ (1 - a) * a ^ k := by positivity
    split_ifs with h
    · simpa using mul_nonneg hc (hDG0 (n - k))
    · have := mul_le_mul_of_nonneg_left (hDG (n - k) (by omega)) hc
      linarith
  have hsplit : Bt B t * Ed a y n = Ed a f n
      + Ed a (fun m => ∑ k ∈ range (m + 1), coeff k (Dt B t) * Gt f t (m - k)) n := by
    simp only [Ed, mul_sum (a := Bt B t), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := y_split hB ht hS hy (n - k)
    linear_combination (1 - a) * a ^ k * this
  have hδ0 : 0 ≤ δ := (by positivity : (0:ℝ) ≤ (s / t) ^ (K + 1)).trans hδ
  have hD3 := D_sum hB hl ht hS hs hst K
  have main := endpoints (E := Ed a f n) (S := S) (g := Ed a (Gt f t) n) (x := f n) (α := α)
    (B := Bt B t) (Bs := Bt B s) (δ := δ) ha ha1 ht hst hat hδ0 hBs hBB hS0
    (sum_nonneg fun k _ => mul_nonneg (by positivity) (hG0 _)) (hf0 n) (Ed_G ht n)
    hgr
    (le_trans (by gcongr) hD3) c1 c2
  -- size of `S`
  have hSB : B 0 * (1 - s / t) * S ≤ Bt B t := by
    have p := partial_mul_le (a := fun k => B k * s ^ k) (b := fun k => coeff k (Dt B t) * s ^ k)
      (fun k => by have := hB k; positivity) (fun k => mul_nonneg (hD k) (by positivity)) 0 K
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at p
    have p2 : ∀ m, ∑ k ∈ range (m + 1), B k * s ^ k * (coeff (m - k) (Dt B t) * s ^ (m - k))
        = wt B t m * s ^ m := by
      intro m
      rw [← conv_D (t := t) hB m, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
      have : s ^ m = s ^ k * s ^ (m - k) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [sum_congr rfl fun m _ => p2 m] at p
    have p3 : ∀ m, wt B t m * t ^ m ≤ Bt B t := fun m => by
      rw [wt, ← tsum_mul_right, Bt]
      refine ((wt_summable ht hS m).mul_right _).tsum_le_tsum_of_inj (fun j => m + j + 1)
        (fun a b h => by simpa using h) (fun k _ => by have := hB k; positivity)
        (fun j => le_of_eq ?_) hS
      rw [show m + j + 1 = (j + 1) + m by ring, pow_add]; ring
    have p4 : (1 - s / t) * ∑ m ∈ range (K + 1), wt B t m * s ^ m ≤ Bt B t := by
      calc _ ≤ (1 - s / t) * ∑ m ∈ range (K + 1), Bt B t * (s / t) ^ m := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by linarith)
            calc _ = wt B t m * t ^ m * (s / t) ^ m := by rw [div_pow]; field_simp
              _ ≤ _ := by gcongr; exact p3 m
        _ = Bt B t * ((∑ m ∈ range (K + 1), (s / t) ^ m) * (1 - s / t)) := by rw [← mul_sum]; ring
        _ = Bt B t * (1 - (s / t) ^ (K + 1)) := by rw [geom_sum_mul_neg]
        _ ≤ Bt B t * 1 := by gcongr; linarith [show (0:ℝ) ≤ (s / t) ^ (K + 1) by positivity]
        _ = _ := mul_one _
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ 1 - s / t by linarith)
    linarith
  have hc : 0 < B 0 * (1 - s / t) := mul_pos (hB 0) (by linarith)
  have hSe : S * e ≤ Bt B t * (e / (B 0 * (1 - s / t))) := by
    rw [← mul_div_assoc, le_div_iff₀ hc]
    calc S * e * (B 0 * (1 - s / t)) = B 0 * (1 - s / t) * S * e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSB he0
  refine le_of_mul_le_mul_left ?_ hBt
  rw [mul_add, hsplit]
  linarith

end
end Lower
