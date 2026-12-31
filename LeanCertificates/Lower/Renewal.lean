import Mathlib

/-!
# A positive renewal equation

If `f (k+1) ≤ s f k` and `s o m ≤ o (m+1)`, the convolution equation `f * y = o` (up to a boundary
term) has a nonnegative solution `y`, and `y` is comparable with `o`.
-/

open Finset PowerSeries

namespace Lower

section
variable {f o : ℕ → ℝ} {s : ℝ}

noncomputable def dS (f : ℕ → ℝ) (s : ℝ) : PowerSeries ℝ := (mk f)⁻¹ * mk fun m => s ^ m
noncomputable def yS (f o : ℕ → ℝ) (s : ℝ) : PowerSeries ℝ := dS f s * mk fun m => o (m + 1) - s * o m

theorem conv_d (h0 : 0 < f 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), f k * coeff (m - k) (dS f s) = s ^ m := by
  have h : mk f * dS f s = mk fun m => s ^ m := by
    rw [dS, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simpa using h0.ne'), one_mul]
  have := congrArg (coeff m) h
  rw [coeff_mul, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa using this

theorem d_nonneg (h0 : 0 < f 0) (_hs : 0 ≤ s) (hf : ∀ k, f (k + 1) ≤ s * f k) (m : ℕ) :
    0 ≤ coeff m (dS f s) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      have := conv_d (s := s) h0 0
      simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.sub_zero] at this
      by_contra h
      push Not at h
      nlinarith
    | succ m =>
      have h1 := conv_d (s := s) h0 (m + 1)
      rw [sum_range_succ', pow_succ, ← conv_d (s := s) h0 m, sum_mul, Nat.sub_zero] at h1
      have h2 : f 0 * coeff (m + 1) (dS f s)
          = ∑ k ∈ range (m + 1), (s * f k - f (k + 1)) * coeff (m - k) (dS f s) := by
        have : ∀ k ∈ range (m + 1), (s * f k - f (k + 1)) * coeff (m - k) (dS f s)
            = f k * coeff (m - k) (dS f s) * s - f (k + 1) * coeff (m + 1 - (k + 1)) (dS f s) := by
          intro k _
          rw [Nat.add_sub_add_right]; ring
        rw [sum_congr rfl this, sum_sub_distrib]; linarith
      have h3 : 0 ≤ f 0 * coeff (m + 1) (dS f s) := by
        rw [h2]
        exact sum_nonneg fun k hk => mul_nonneg (by linarith [hf k]) (ih _ (by omega))
      exact nonneg_of_mul_nonneg_right h3 h0

theorem y_eq (m : ℕ) : coeff m (yS f o s)
    = ∑ k ∈ range (m + 1), coeff k (dS f s) * (o (m - k + 1) - s * o (m - k)) := by
  rw [yS, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- The renewal equation. -/
theorem conv_y (h0 : 0 < f 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), f k * coeff (m - k) (yS f o s) = o (m + 1) - s ^ (m + 1) * o 0 := by
  have h : mk f * yS f o s = (mk fun m => s ^ m) * mk fun m => o (m + 1) - s * o m := by
    rw [yS, dS, ← mul_assoc, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simpa using h0.ne'), one_mul]
  have h1 := congrArg (coeff m) h
  rw [coeff_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  simp only [coeff_mk] at h1
  rw [h1]
  clear h h1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', Nat.sub_zero]
    have : ∀ k ∈ range (m + 1), s ^ (k + 1) * (o (m + 1 - (k + 1) + 1) - s * o (m + 1 - (k + 1)))
        = s * (s ^ k * (o (m - k + 1) - s * o (m - k))) := by
      intro k _; rw [Nat.add_sub_add_right]; ring
    rw [sum_congr rfl this, ← mul_sum, ih]; ring

/-- Products of partial sums and partial sums of convolutions. -/
theorem partial_mul_le {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (K L : ℕ) :
    (∑ k ∈ range (K + 1), a k) * ∑ k ∈ range (L + 1), b k
      ≤ ∑ m ∈ range (K + L + 1), ∑ k ∈ range (m + 1), a k * b (m - k) := by
  have e : ∀ m, ∑ k ∈ range (m + 1), a k * b (m - k) = ∑ x ∈ antidiagonal m, a x.1 * b x.2 :=
    fun m => (Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x : ℕ × ℕ => a x.1 * b x.2) m).symm
  simp only [e]
  rw [sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_le_sum_of_injOn (fun x => ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_
  · intro x _ y _ h
    simp only [Sigma.mk.injEq] at h
    exact eq_of_heq h.2
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_product, mem_range, mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz ⊢
    exact ⟨by omega, trivial⟩
  · intro x _; exact le_rfl
  · intro x _ _; exact mul_nonneg (ha _) (hb _)

theorem le_partial_mul {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (K : ℕ) :
    ∑ m ∈ range (K + 1), ∑ k ∈ range (m + 1), a k * b (m - k)
      ≤ (∑ k ∈ range (K + 1), a k) * ∑ k ∈ range (K + 1), b k := by
  have e : ∀ m, ∑ k ∈ range (m + 1), a k * b (m - k) = ∑ x ∈ antidiagonal m, a x.1 * b x.2 :=
    fun m => (Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x : ℕ × ℕ => a x.1 * b x.2) m).symm
  simp only [e]
  rw [sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_le_sum_of_injOn (fun x => x.2) ?_ ?_ ?_ ?_
  · rintro ⟨m, x⟩ hx ⟨n, y⟩ hy h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, HasAntidiagonal.mem_antidiagonal] at hx hy
    simp only at h
    subst h
    obtain rfl : m = n := hx.2.symm.trans hy.2
    rfl
  · intro x hx
    obtain ⟨⟨m, z⟩, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_product, mem_range, mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz ⊢
    omega
  · intro x _; exact le_rfl
  · intro x _ _; exact mul_nonneg (ha _) (hb _)

/-- **Upper bound**: `y ≤ C o`. -/
theorem y_le (h0 : 0 < f 0) (hf0 : ∀ k, 0 ≤ f k) (hs : 0 < s) (hf : ∀ k, f (k + 1) ≤ s * f k)
    (ho : ∀ m, 0 < o m) {t q : ℝ} (ht : 1 ≤ t) (hst : s * t < 1) (_hq : 0 ≤ q) (hsq : s * q ≤ 1)
    (hot : ∀ m, o m ≤ t * o (m + 1)) (hoq : ∀ m, q * o (m + 1) ≤ o m) (K m : ℕ) :
    coeff m (yS f o s) * ((1 - s * t) * ∑ k ∈ range (K + 1), f k) ≤ (1 - s * q) * o (m + 1) := by
  have ht0 : 0 < t := by linarith
  have hd := d_nonneg h0 hs.le hf
  have hpow : ∀ k j, o j ≤ t ^ k * o (j + k) := by
    intro k; induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      calc o j ≤ t ^ k * o (j + k) := ih j
        _ ≤ t ^ k * (t * o (j + k + 1)) := by gcongr; exact hot _
        _ = _ := by rw [pow_succ, add_assoc]; ring
  have h1 : coeff m (yS f o s) ≤ (1 - s * q) * o (m + 1)
      * ∑ k ∈ range (m + 1), t ^ k * coeff k (dS f s) := by
    rw [y_eq, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    have h2 := hpow k (m - k + 1)
    rw [show m - k + 1 + k = m + 1 by omega] at h2
    have h3 : o (m - k + 1) - s * o (m - k) ≤ (1 - s * q) * o (m - k + 1) := by
      nlinarith [hoq (m - k)]
    calc coeff k (dS f s) * (o (m - k + 1) - s * o (m - k))
        ≤ coeff k (dS f s) * ((1 - s * q) * (t ^ k * o (m + 1))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))) (hd k)
      _ = _ := by ring
  have h4 : (1 - s * t) * ((∑ k ∈ range (K + 1), f k) * ∑ k ∈ range (m + 1), t ^ k * coeff k (dS f s))
      ≤ 1 := by
    have h5 := partial_mul_le (a := fun k => t ^ k * f k) (b := fun k => t ^ k * coeff k (dS f s))
      (fun k => mul_nonneg (by positivity) (hf0 k)) (fun k => mul_nonneg (by positivity) (hd k)) K m
    have h6 : ∀ n ∈ range (K + m + 1), ∑ k ∈ range (n + 1), t ^ k * f k
        * (t ^ (n - k) * coeff (n - k) (dS f s)) = (s * t) ^ n := by
      intro n _
      rw [mul_pow, ← conv_d (s := s) h0 n, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [sum_congr rfl h6] at h5
    have h7 : ∑ k ∈ range (K + 1), f k ≤ ∑ k ∈ range (K + 1), t ^ k * f k :=
      sum_le_sum fun k _ => le_mul_of_one_le_left (hf0 k) (one_le_pow₀ ht)
    have h8 : 0 ≤ ∑ k ∈ range (m + 1), t ^ k * coeff k (dS f s) :=
      sum_nonneg fun k _ => mul_nonneg (by positivity) (hd k)
    have h9 : (1 - s * t) * ∑ n ∈ range (K + m + 1), (s * t) ^ n = 1 - (s * t) ^ (K + m + 1) := by
      rw [mul_comm]; exact geom_sum_mul_neg _ _
    calc _ ≤ (1 - s * t) * ∑ n ∈ range (K + m + 1), (s * t) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact (mul_le_mul_of_nonneg_right h7 h8).trans h5
      _ ≤ 1 := by rw [h9]; linarith [pow_nonneg (mul_pos hs ht0).le (K + m + 1)]
  have h10 : 0 ≤ (1 - s * t) * ∑ k ∈ range (K + 1), f k :=
    mul_nonneg (by linarith) (sum_nonneg fun k _ => hf0 k)
  have h11 : 0 ≤ (1 - s * q) * o (m + 1) := mul_nonneg (by linarith) (ho _).le
  calc _ ≤ (1 - s * q) * o (m + 1) * (∑ k ∈ range (m + 1), t ^ k * coeff k (dS f s))
        * ((1 - s * t) * ∑ k ∈ range (K + 1), f k) := mul_le_mul_of_nonneg_right h1 h10
    _ = (1 - s * q) * o (m + 1) * ((1 - s * t) * ((∑ k ∈ range (K + 1), f k)
        * ∑ k ∈ range (m + 1), t ^ k * coeff k (dS f s))) := by ring
    _ ≤ (1 - s * q) * o (m + 1) * 1 := mul_le_mul_of_nonneg_left h4 h11
    _ = _ := mul_one _

/-- **Lower bound**: `y ≥ c o`. -/
theorem le_y (h0 : 0 < f 0) (hf0 : ∀ k, 0 ≤ f k) (hs : 0 < s) (hf : ∀ k, f (k + 1) ≤ s * f k)
    (ho : ∀ m, 0 < o m) {t q F : ℝ} (ht : 1 ≤ t) (hst : s * t < 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hot : ∀ m, o m ≤ t * o (m + 1)) (hoq : ∀ m, q * o (m + 1) ≤ o m)
    {K m : ℕ} (hK : K ≤ m) (hF : ∑ k ∈ range (K + 1), f k ≤ F) :
    (1 - s * t) * (1 - s ^ (K + 1)) * q ^ K * o (m + 1) ≤ (1 - s) * F * coeff m (yS f o s) := by
  have hd := d_nonneg h0 hs.le hf
  have hpow : ∀ k j, q ^ k * o (j + k) ≤ o j := by
    intro k; induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      calc q ^ (k + 1) * o (j + (k + 1)) = q ^ k * (q * o (j + k + 1)) := by
            rw [pow_succ, add_assoc]; ring
        _ ≤ q ^ k * o (j + k) := by gcongr; exact hoq _
        _ ≤ _ := ih j
  have hl : ∀ j, (1 - s * t) * o (j + 1) ≤ o (j + 1) - s * o j := fun j => by nlinarith [hot j]
  have h1 : (1 - s * t) * q ^ K * o (m + 1) * ∑ k ∈ range (K + 1), coeff k (dS f s)
      ≤ coeff m (yS f o s) := by
    rw [y_eq, mul_sum]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by omega : K + 1 ≤ m + 1)) fun k _ _ => ?_)
    · have hk' : k ≤ K := by simpa [Nat.lt_succ_iff] using hk
      have h2 := hpow k (m - k + 1)
      rw [show m - k + 1 + k = m + 1 by omega] at h2
      have h3 : q ^ K * o (m + 1) ≤ o (m - k + 1) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq1 hk') (ho _).le).trans h2
      calc _ = coeff k (dS f s) * ((1 - s * t) * (q ^ K * o (m + 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left h3 (by linarith)).trans (hl _)) (hd k)
    · exact mul_nonneg (hd k) ((mul_nonneg (by linarith) (ho _).le).trans (hl _))
  have h2 : ∑ n ∈ range (K + 1), s ^ n ≤ F * ∑ k ∈ range (K + 1), coeff k (dS f s) := by
    have := le_partial_mul hf0 hd K
    rw [sum_congr rfl fun n _ => conv_d (s := s) h0 n] at this
    exact this.trans (mul_le_mul_of_nonneg_right hF (sum_nonneg fun k _ => hd k))
  have h3 : (∑ n ∈ range (K + 1), s ^ n) * (1 - s) = 1 - s ^ (K + 1) := geom_sum_mul_neg _ _
  have hF0 : 0 ≤ F := (sum_nonneg fun k _ => hf0 k).trans hF
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have h5 : 0 ≤ (1 - s * t) * q ^ K * o (m + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (ho _).le
  calc _ = (1 - s * t) * q ^ K * o (m + 1) * ((∑ n ∈ range (K + 1), s ^ n) * (1 - s)) := by
        rw [h3]; ring
    _ ≤ (1 - s * t) * q ^ K * o (m + 1) * ((F * ∑ k ∈ range (K + 1), coeff k (dS f s)) * (1 - s)) := by
        gcongr
    _ = (1 - s) * F * ((1 - s * t) * q ^ K * o (m + 1) * ∑ k ∈ range (K + 1), coeff k (dS f s)) := by
        ring
    _ ≤ _ := by gcongr

end
end Lower
