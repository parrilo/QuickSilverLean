import LeanCertificates.Lower.Gain

/-! # Repairing a truncated kernel, and one step of the logarithmic potential -/

open Finset

namespace Lower

/-- A kernel that is almost invariant can be corrected to an exactly invariant one, at a small
relative cost. -/
theorem repair {A : Finset ℕ} (hA : A.Nonempty) {N r : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} {τ c : ℝ}
    (hN : ∀ i ∈ A, 0 < N i) (hr : ∀ i ∈ A, 0 < r i) (hκ : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ κ i j)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc : 0 < c)
    (row1 : ∀ i ∈ A, ∑ j ∈ A, κ i j ≤ r i) (row2 : ∀ i ∈ A, (1 - τ) * r i ≤ ∑ j ∈ A, κ i j)
    (col1 : ∀ j ∈ A, ∑ i ∈ A, N i * κ i j ≤ N j * r j)
    (col2 : ∀ j ∈ A, (1 - τ) * (N j * r j) ≤ ∑ i ∈ A, N i * κ i j)
    (low : ∀ i ∈ A, ∀ j ∈ A, c * (r i * (N j * r j)) ≤ κ i j * ∑ i ∈ A, N i * r i) :
    ∃ π : ℕ → ℕ → ℝ, (∀ i ∈ A, ∀ j ∈ A, 0 ≤ π i j) ∧ (∀ i ∈ A, ∑ j ∈ A, π i j = r i) ∧
      (∀ j ∈ A, ∑ i ∈ A, N i * π i j = N j * r j) ∧
      ∀ i ∈ A, ∀ j ∈ A, π i j ≤ (1 + 4 * τ / c) * κ i j := by
  set F := ∑ i ∈ A, N i * r i with hF
  have ho : ∀ i ∈ A, 0 < N i * r i := fun i hi => mul_pos (hN i hi) (hr i hi)
  have hF0 : 0 < F := sum_pos ho hA
  let α : ℕ → ℝ := fun i => r i - (1 - τ) * ∑ j ∈ A, κ i j
  let γ : ℕ → ℝ := fun j => N j * r j - (1 - τ) * ∑ i ∈ A, N i * κ i j
  have h1τ : 0 ≤ 1 - τ := by linarith
  have α1 : ∀ i ∈ A, τ * r i ≤ α i := fun i hi => by
    have := mul_le_mul_of_nonneg_left (row1 i hi) h1τ
    simp only [α]; linarith
  have α2 : ∀ i ∈ A, α i ≤ 2 * τ * r i := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_left (row2 i hi) h1τ
    have h2 := mul_nonneg (sq_nonneg τ) (hr i hi).le
    simp only [α]; nlinarith
  have γ1 : ∀ j ∈ A, τ * (N j * r j) ≤ γ j := fun j hj => by
    have := mul_le_mul_of_nonneg_left (col1 j hj) h1τ
    simp only [γ]; linarith
  have γ2 : ∀ j ∈ A, γ j ≤ 2 * τ * (N j * r j) := fun j hj => by
    have h1 := mul_le_mul_of_nonneg_left (col2 j hj) h1τ
    have h2 := mul_nonneg (sq_nonneg τ) (ho j hj).le
    simp only [γ]; nlinarith
  set b := ∑ j ∈ A, γ j with hb
  have hb' : ∑ i ∈ A, N i * α i = b := by
    simp only [hb, α, γ, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hb1 : τ * F ≤ b := by rw [hF, mul_sum]; exact sum_le_sum γ1
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine ⟨fun i j => (1 - τ) * κ i j + α i * γ j / b, fun i hi j hj => ?_, fun i hi => ?_,
    fun j hj => ?_, fun i hi j hj => ?_⟩
  · have a1 := (mul_pos hτ (hr i hi)).le.trans (α1 i hi)
    have a2 := (mul_pos hτ (ho j hj)).le.trans (γ1 j hj)
    have := hκ i hi j hj
    positivity
  · rw [sum_add_distrib, ← mul_sum, ← Finset.sum_div, ← mul_sum, ← hb]
    simp only [α]; field_simp; ring
  · have e : ∀ i ∈ A, N i * ((1 - τ) * κ i j + α i * γ j / b)
        = (1 - τ) * (N i * κ i j) + N i * α i * (γ j / b) := fun i _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← sum_mul, hb']
    simp only [γ]; field_simp; ring
  · have a0 := hκ i hi j hj
    have a1 : α i * γ j / b ≤ 4 * τ * (r i * (N j * r j)) / F := by
      rw [div_le_div_iff₀ hb0 hF0]
      have h1 : α i * γ j ≤ (2 * τ * r i) * (2 * τ * (N j * r j)) :=
        mul_le_mul (α2 i hi) (γ2 j hj) ((mul_pos hτ (ho j hj)).le.trans (γ1 j hj))
          (by have := hr i hi; positivity)
      have h2 : 0 < r i * (N j * r j) := mul_pos (hr i hi) (ho j hj)
      calc α i * γ j * F ≤ (2 * τ * r i) * (2 * τ * (N j * r j)) * F := by gcongr
        _ = 4 * τ * (r i * (N j * r j)) * (τ * F) := by ring
        _ ≤ 4 * τ * (r i * (N j * r j)) * b := mul_le_mul_of_nonneg_left hb1 (by positivity)
    have a2 : 4 * τ * (r i * (N j * r j)) / F ≤ 4 * τ / c * κ i j := by
      rw [div_le_iff₀ hF0]
      calc 4 * τ * (r i * (N j * r j)) = 4 * τ / c * (c * (r i * (N j * r j))) := by field_simp
        _ ≤ 4 * τ / c * (κ i j * F) := mul_le_mul_of_nonneg_left (low i hi j hj) (by positivity)
        _ = _ := by ring
    nlinarith [mul_nonneg hτ.le a0]

/-- **One step of the potential.** -/
theorem potential_step {A : Finset ℕ} (hA : A.Nonempty) {N r t a a' : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} {τ c : ℝ}
    (hN : ∀ i ∈ A, 0 < N i) (hr : ∀ i ∈ A, 0 < r i) (hr1 : ∀ i ∈ A, r i ≤ 1)
    (hκ : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ κ i j) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc : 0 < c)
    (row1 : ∀ i ∈ A, ∑ j ∈ A, κ i j ≤ r i) (row2 : ∀ i ∈ A, (1 - τ) * r i ≤ ∑ j ∈ A, κ i j)
    (col1 : ∀ j ∈ A, ∑ i ∈ A, N i * κ i j ≤ N j * r j)
    (col2 : ∀ j ∈ A, (1 - τ) * (N j * r j) ≤ ∑ i ∈ A, N i * κ i j)
    (low : ∀ i ∈ A, ∀ j ∈ A, c * (r i * (N j * r j)) ≤ κ i j * ∑ i ∈ A, N i * r i)
    (ht : ∀ i ∈ A, 0 < t i) (ha : ∀ i ∈ A, 0 < a i)
    (step : ∀ i ∈ A, t i * ((1 - r i) * a i + ∑ j ∈ A, κ i j * a j) ≤ a' i) :
    ∑ i ∈ A, N i * Real.log (t i) + ∑ i ∈ A, N i * Real.log (a i)
      - 4 * τ / c * ∑ i ∈ A, N i * r i ≤ ∑ i ∈ A, N i * Real.log (a' i) := by
  obtain ⟨π, p0, p1, p2, p3⟩ := repair hA hN hr hκ hτ hτ1 hc row1 row2 col1 col2 low
  set σ := 4 * τ / c with hσ
  have hσ0 : 0 < σ := by positivity
  have key : ∀ i ∈ A, Real.log (t i) + ((1 - r i) * Real.log (a i)
      + ∑ j ∈ A, π i j * (Real.log (a j) - σ)) ≤ Real.log (a' i) := by
    intro i hi
    set u := (1 - r i) * a i + ∑ j ∈ A, π i j * (a j / (1 + σ)) with hu
    have h1 : u ≤ (1 - r i) * a i + ∑ j ∈ A, κ i j * a j := by
      rw [hu]
      refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
      have := p3 i hi j hj
      have h2 := (ha j hj).le
      calc π i j * (a j / (1 + σ)) ≤ (1 + σ) * κ i j * (a j / (1 + σ)) := by gcongr
        _ = _ := by field_simp
    have hu0 : 0 < u := by
      have h2 : 0 < ∑ j ∈ A, π i j := by rw [p1 i hi]; exact hr i hi
      obtain ⟨j, hj, hj0⟩ := exists_lt_of_sum_lt (s := A) (f := fun _ => 0) (g := π i) (by simpa using h2)
      have h3 : 0 < ∑ j ∈ A, π i j * (a j / (1 + σ)) :=
        sum_pos' (fun k hk => mul_nonneg (p0 i hi k hk) (div_nonneg (ha k hk).le (by positivity)))
          ⟨j, hj, mul_pos hj0 (div_pos (ha j hj) (by positivity))⟩
      have h4 : 0 ≤ (1 - r i) * a i := mul_nonneg (by linarith [hr1 i hi]) (ha i hi).le
      linarith
    have tan : ∀ z, 0 < z → Real.log z ≤ z / u - 1 + Real.log u := by
      intro z hz
      have := Real.log_le_sub_one_of_pos (div_pos hz hu0)
      rw [Real.log_div hz.ne' hu0.ne'] at this; linarith
    have h5 : (1 - r i) * Real.log (a i) + ∑ j ∈ A, π i j * (Real.log (a j) - σ) ≤ Real.log u := by
      have e1 : ∀ j ∈ A, π i j * (Real.log (a j) - σ)
          ≤ π i j * (a j / (1 + σ) / u) + π i j * (-1 + Real.log u) := by
        intro j hj
        have h6 := tan _ (div_pos (ha j hj) (by positivity : 0 < 1 + σ))
        rw [Real.log_div (ha j hj).ne' (by positivity)] at h6
        have h7 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + σ)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) (p0 i hi j hj)
      have e2 := mul_le_mul_of_nonneg_left (tan _ (ha i hi)) (by linarith [hr1 i hi] : 0 ≤ 1 - r i)
      have e3 := sum_le_sum e1
      rw [sum_add_distrib, ← sum_mul, p1 i hi] at e3
      have e4 : (1 - r i) * (a i / u) + ∑ j ∈ A, π i j * (a j / (1 + σ) / u) = 1 := by
        have e5 : ((1 - r i) * a i + ∑ j ∈ A, π i j * (a j / (1 + σ))) / u = 1 := by
          rw [← hu]; exact div_self hu0.ne'
        rw [add_div, Finset.sum_div] at e5
        refine Eq.trans ?_ e5
        rw [mul_div_assoc]
        congr 1
        exact sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
      nlinarith
    calc _ ≤ Real.log (t i) + Real.log u := by linarith
      _ = Real.log (t i * u) := (Real.log_mul (ht i hi).ne' hu0.ne').symm
      _ ≤ _ := Real.log_le_log (mul_pos (ht i hi) hu0)
        ((mul_le_mul_of_nonneg_left h1 (ht i hi).le).trans (step i hi))
  have h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (key i hi) (hN i hi).le
  refine le_trans (le_of_eq ?_) h
  have e : ∑ i ∈ A, N i * ∑ j ∈ A, π i j * (Real.log (a j) - σ)
      = ∑ j ∈ A, N j * r j * (Real.log (a j) - σ) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← p2 j hj, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∀ i ∈ A, N i * (Real.log (t i) + ((1 - r i) * Real.log (a i)
      + ∑ j ∈ A, π i j * (Real.log (a j) - σ))) = N i * Real.log (t i) + N i * ((1 - r i) * Real.log (a i))
      + N i * ∑ j ∈ A, π i j * (Real.log (a j) - σ) := fun i _ => by ring
  have e3 : ∑ i ∈ A, N i * ((1 - r i) * Real.log (a i)) + ∑ j ∈ A, N j * r j * (Real.log (a j) - σ)
      = ∑ i ∈ A, N i * Real.log (a i) - σ * ∑ i ∈ A, N i * r i := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl e2, sum_add_distrib, sum_add_distrib, e]
  linarith

/-- Riemann sums of the gain, uniformly on compact windows. -/
theorem riem_gain (p S : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ l₀ > 0, ∀ l s₀ : ℝ, ∀ J : ℕ, 0 < l → l ≤ l₀ →
    -S ≤ s₀ → s₀ + l * J ≤ S →
    (∫ s in s₀..(s₀ + l * J), gg p s) - ε * (l * J) ≤ ∑ i ∈ range J, l * gg p (s₀ + l * i) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    ((gg_cont p).continuousOn (s := Set.Icc (-S) S))
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
  refine ⟨d, hd, fun l s₀ J hl hl0 h1 h2 => ?_⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := gg p) (μ := MeasureTheory.volume)
    (a := fun i : ℕ => s₀ + l * i) (n := J) fun k _ => (gg_cont p).intervalIntegrable _ _
  simp only [Nat.cast_zero, mul_zero, add_zero] at hsum
  rw [← hsum]
  have e : ε * (l * J) = ∑ _i ∈ range J, ε * l := by simp; ring
  rw [e, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' : ((i : ℝ) + 1) ≤ J := by exact_mod_cast mem_range.1 hi
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have h3 : l * ((i : ℝ) + 1) ≤ l * J := by gcongr
  have h4 : 0 ≤ l * (i : ℝ) := by positivity
  have h5 : ∀ s ∈ Set.Icc (s₀ + l * (i : ℝ)) (s₀ + l * ((i + 1 : ℕ) : ℝ)),
      gg p s ≤ gg p (s₀ + l * i) + ε := by
    intro s hs
    push_cast at hs
    have := hd' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (s₀ + l * i) ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
    rw [Real.dist_eq] at this
    linarith [(abs_le.1 this).2]
  have h6 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by push_cast; linarith : s₀ + l * (i : ℝ) ≤ s₀ + l * ((i + 1 : ℕ) : ℝ))
    ((gg_cont p).intervalIntegrable _ _) (intervalIntegrable_const (c := gg p (s₀ + l * i) + ε)) h5
  rw [intervalIntegral.integral_const] at h6
  push_cast at h6 ⊢
  simp only [smul_eq_mul] at h6
  linarith

end Lower
