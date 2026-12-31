import LeanCertificates.Lower.Basic

/-!
# The convex wall that turns an overshoot (Appendix C2)

`W(u,z) = N(N+1)/2 ∫₀ᴺ t^(N-1) 2N [u - t z]_N dt` is convex on the plane and equals
`u^(N+2) / ((N+2) z^N)` for `0 ≤ u ≤ N min(z,1)`. There its downhill direction is tangent to
`N/(N+2) u² + z² = const`.
-/

open intervalIntegral

namespace Lower

theorem ramp_lip {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) : |ramp ρ s - ramp ρ t| ≤ |s - t| := by
  have key : ∀ a b : ℝ, ramp ρ a - ramp ρ b ≤ |a - b| := fun a b => by
    have h1 := ramp_sub hρ a b
    have h2 : ramp' ρ a * (a - b) ≤ 1 * |a - b| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (ramp'_nonneg _ _)).trans
        (mul_le_mul_of_nonneg_right (ramp'_le _ _) (abs_nonneg _))
    linarith
  exact abs_sub_le_iff.2 ⟨key s t, by rw [abs_sub_comm]; exact key t s⟩

theorem ramp_cont {ρ : ℝ} (hρ : 0 < ρ) : Continuous (ramp ρ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    simpa [Real.dist_eq] using ramp_lip hρ s t).continuous

theorem ramp'_cont (ρ : ℝ) : Continuous (ramp' ρ) := by unfold ramp'; fun_prop

section
variable (N : ℕ)

noncomputable def wc (t : ℝ) : ℝ := (N : ℝ) * (N + 1) / 2 * t ^ (N - 1)
noncomputable def wF (u z : ℝ) : ℝ := ∫ t in (0 : ℝ)..N, wc N t * (2 * N * ramp N (u - t * z))
noncomputable def wU (u z : ℝ) : ℝ := ∫ t in (0 : ℝ)..N, wc N t * (2 * N * ramp' N (u - t * z))
noncomputable def wZ (u z : ℝ) : ℝ := ∫ t in (0 : ℝ)..N, wc N t * (t * (2 * N * ramp' N (u - t * z)))

variable {N}

theorem wc_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ wc N t := by unfold wc; positivity

variable (hN : 1 ≤ N)
include hN

theorem wF_int (u z : ℝ) : IntervalIntegrable (fun t => wc N t * (2 * N * ramp N (u - t * z)))
    MeasureTheory.volume 0 N := by
  have := ramp_cont (ρ := N) (by positivity)
  exact Continuous.intervalIntegrable (by unfold wc; fun_prop) _ _
omit hN in
theorem wU_int (u z : ℝ) : IntervalIntegrable (fun t => wc N t * (2 * N * ramp' N (u - t * z)))
    MeasureTheory.volume 0 N := by
  have := ramp'_cont N
  exact Continuous.intervalIntegrable (by unfold wc; fun_prop) _ _
omit hN in
theorem wZ_int (u z : ℝ) : IntervalIntegrable
    (fun t => wc N t * (t * (2 * N * ramp' N (u - t * z)))) MeasureTheory.volume 0 N := by
  have := ramp'_cont N
  exact Continuous.intervalIntegrable (by unfold wc; fun_prop) _ _

theorem w_sub (u z u' z' : ℝ) : wF N u z + wU N u z * (u' - u) - wZ N u z * (z' - z)
    ≤ wF N u' z' := by
  have hN0 : (0 : ℝ) < N := by positivity
  unfold wF wU wZ
  rw [← integral_mul_const, ← integral_mul_const,
    ← integral_add (wF_int hN _ _) ((wU_int _ _).mul_const _),
    ← integral_sub ((wF_int hN _ _).add ((wU_int _ _).mul_const _)) ((wZ_int _ _).mul_const _)]
  refine integral_mono_on hN0.le (((wF_int hN _ _).add ((wU_int _ _).mul_const _)).sub
    ((wZ_int _ _).mul_const _)) (wF_int hN _ _) fun t ht => ?_
  have h1 := ramp_sub hN0 (u - t * z) (u' - t * z')
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (wc_nonneg (N := N) ht.1)
    (by positivity : (0 : ℝ) ≤ 2 * N))
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring

theorem wF_nonneg (u z : ℝ) : 0 ≤ wF N u z :=
  integral_nonneg (by positivity) fun t ht => mul_nonneg (wc_nonneg ht.1)
    (mul_nonneg (by positivity) (ramp_nonneg (by positivity) _))
omit hN in
theorem wU_nonneg (u z : ℝ) : 0 ≤ wU N u z :=
  integral_nonneg (by positivity) fun t ht => mul_nonneg (wc_nonneg ht.1)
    (mul_nonneg (by positivity) (ramp'_nonneg _ _))
omit hN in
theorem wZ_nonneg (u z : ℝ) : 0 ≤ wZ N u z :=
  integral_nonneg (by positivity) fun t ht => mul_nonneg (wc_nonneg ht.1)
    (mul_nonneg ht.1 (mul_nonneg (by positivity) (ramp'_nonneg _ _)))

theorem w_flat {u z : ℝ} (hu : u ≤ 0) (hz : 0 ≤ z) : wF N u z = 0 ∧ wU N u z = 0 ∧ wZ N u z = 0 := by
  have hN0 : (0 : ℝ) < N := by positivity
  have key : ∀ t ∈ Set.uIcc (0 : ℝ) N, u - t * z ≤ 0 := fun t ht => by
    rw [Set.uIcc_of_le hN0.le] at ht; nlinarith [mul_nonneg ht.1 hz]
  refine ⟨?_, ?_, ?_⟩
  · unfold wF
    rw [integral_congr (g := fun _ => 0) fun t ht => by simp [ramp_of_nonpos (key t ht)]]; simp
  · unfold wU
    rw [integral_congr (g := fun _ => 0) fun t ht => by simp [ramp'_of_nonpos hN0 (key t ht)]]; simp
  · unfold wZ
    rw [integral_congr (g := fun _ => 0) fun t ht => by simp [ramp'_of_nonpos hN0 (key t ht)]]; simp

omit hN in
theorem wc_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) N) : wc N t ≤ wc N N := by
  unfold wc; gcongr; exacts [ht.1, ht.2]

/-- Both partial derivatives are bounded and Lipschitz. -/
theorem w_bounds : ∃ K : ℝ, 0 < K ∧ (∀ u z, wU N u z ≤ K ∧ wZ N u z ≤ K) ∧
    ∀ u z u' z', |wU N u z - wU N u' z'| ≤ K * (|u - u'| + |z - z'|) ∧
      |wZ N u z - wZ N u' z'| ≤ K * (|u - u'| + |z - z'|) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc0 : 0 < wc N N := by unfold wc; positivity
  have bd : ∀ f : ℝ → ℝ, ∀ C, (∀ t ∈ Set.uIoc (0 : ℝ) N, ‖f t‖ ≤ C) → |∫ t in (0 : ℝ)..N, f t| ≤ C * N :=
    fun f C h => by
      have := norm_integral_le_of_norm_le_const h
      rwa [sub_zero, abs_of_pos hN0, Real.norm_eq_abs] at this
  have mem : ∀ {t}, t ∈ Set.uIoc (0 : ℝ) N → t ∈ Set.Icc (0 : ℝ) N := fun {t} ht => by
    rw [Set.uIoc_of_le hN0.le] at ht; exact ⟨ht.1.le, ht.2⟩
  refine ⟨wc N N * (N * (2 * N * N)) * N, by positivity, fun u z => ⟨?_, ?_⟩,
    fun u z u' z' => ⟨?_, ?_⟩⟩
  · refine (le_abs_self _).trans (bd _ _ fun t ht => ?_)
    have h := mem ht
    have h2 := ramp'_nonneg N (u - t * z)
    rw [Real.norm_of_nonneg (mul_nonneg (wc_nonneg h.1) (by positivity))]
    refine mul_le_mul (wc_le h) ?_ (by positivity) hc0.le
    calc 2 * N * ramp' N (u - t * z) ≤ 2 * N * 1 := by gcongr; exact ramp'_le _ _
      _ ≤ _ := by nlinarith [mul_pos hN0 hN0]
  · refine (le_abs_self _).trans (bd _ _ fun t ht => ?_)
    have h := mem ht
    have h2 := ramp'_nonneg N (u - t * z)
    rw [Real.norm_of_nonneg (mul_nonneg (wc_nonneg h.1) (mul_nonneg h.1 (by positivity)))]
    refine mul_le_mul (wc_le h) ?_ (mul_nonneg h.1 (by positivity)) hc0.le
    calc t * (2 * N * ramp' N (u - t * z)) ≤ N * (2 * N * 1) := by
          gcongr; exacts [h.2, ramp'_le _ _]
      _ ≤ _ := by gcongr
  · unfold wU
    rw [← integral_sub (wU_int _ _) (wU_int _ _)]
    rw [show wc N N * (N * (2 * N * N)) * N * (|u - u'| + |z - z'|)
      = wc N N * (N * (2 * N * N)) * (|u - u'| + |z - z'|) * N by ring]
    refine bd _ _ fun t ht => ?_
    have h := mem ht
    have h3 := ramp'_lip hN0 (u - t * z) (u' - t * z')
    have h4 : |u - t * z - (u' - t * z')| ≤ N * (|u - u'| + |z - z'|) := by
      rw [show u - t * z - (u' - t * z') = (u - u') - t * (z - z') by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h.1, mul_add]
      gcongr
      · exact le_mul_of_one_le_left (abs_nonneg _) hN1
      · exact h.2
    rw [← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wc_nonneg h.1),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * N), mul_assoc (wc N N)]
    refine mul_le_mul (wc_le h) ?_ (by positivity) hc0.le
    calc 2 * N * |ramp' N (u - t * z) - ramp' N (u' - t * z')|
        ≤ 2 * N * (1 / N * (N * (|u - u'| + |z - z'|))) := by
          gcongr; exact h3.trans (by gcongr)
      _ = 2 * N * (|u - u'| + |z - z'|) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_pos hN0 hN0, mul_le_mul hN1 hN1 zero_le_one hN0.le]
  · unfold wZ
    rw [← integral_sub (wZ_int _ _) (wZ_int _ _)]
    rw [show wc N N * (N * (2 * N * N)) * N * (|u - u'| + |z - z'|)
      = wc N N * (N * (2 * N * N)) * (|u - u'| + |z - z'|) * N by ring]
    refine bd _ _ fun t ht => ?_
    have h := mem ht
    have h3 := ramp'_lip hN0 (u - t * z) (u' - t * z')
    have h4 : |u - t * z - (u' - t * z')| ≤ N * (|u - u'| + |z - z'|) := by
      rw [show u - t * z - (u' - t * z') = (u - u') - t * (z - z') by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h.1, mul_add]
      gcongr
      · exact le_mul_of_one_le_left (abs_nonneg _) hN1
      · exact h.2
    rw [← mul_sub, ← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (wc_nonneg h.1), abs_of_nonneg h.1,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * N), mul_assoc (wc N N)]
    refine mul_le_mul (wc_le h) ?_ (mul_nonneg h.1 (by positivity)) hc0.le
    calc t * (2 * N * |ramp' N (u - t * z) - ramp' N (u' - t * z')|)
        ≤ N * (2 * N * (1 / N * (N * (|u - u'| + |z - z'|)))) := by
          gcongr
          · exact h.2
          · exact h3.trans (by gcongr)
      _ = N * (2 * N) * (|u - u'| + |z - z'|) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        gcongr
        nlinarith [mul_pos hN0 hN0]

omit hN in
theorem poly_int (n : ℕ) (c u z b : ℝ) : ∫ t in (0 : ℝ)..b, c * t ^ n * (2 * (u - t * z))
    = 2 * c * (u * b ^ (n + 1) / (n + 1) - z * b ^ (n + 2) / (n + 2)) := by
  have e : ∀ t : ℝ, c * t ^ n * (2 * (u - t * z)) = 2 * c * u * t ^ n - 2 * c * z * t ^ (n + 1) :=
    fun t => by rw [pow_succ]; ring
  simp_rw [e]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_const_mul,
    integral_pow, integral_pow]
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  simp; ring

/-- Clipping is inactive and the integral stops at `u/z`. -/
theorem cut_int {u z : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ N) (hz : 0 < z) (huz : u ≤ N * z) (n : ℕ) (c : ℝ) :
    ∫ t in (0 : ℝ)..N, c * t ^ n * (2 * N * ramp' N (u - t * z))
      = 2 * c * (u * (u / z) ^ (n + 1) / (n + 1) - z * (u / z) ^ (n + 2) / (n + 2)) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have h1 : 0 ≤ u / z := by positivity
  have h2 : u / z ≤ N := (div_le_iff₀ hz).2 huz
  have hc := ramp'_cont N
  rw [← integral_add_adjacent_intervals (b := u / z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← poly_int]
  rw [integral_congr (a := u / z) (b := N) (g := fun _ => 0), integral_zero, add_zero]
  · refine integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h1] at ht
    have h3 : t * z ≤ u := (le_div_iff₀ hz).1 ht.2
    have h4 := mul_nonneg ht.1 hz.le
    rw [ramp'_mid hN0 (by linarith) (by linarith)]
    field_simp
  · intro t ht
    rw [Set.uIcc_of_le h2] at ht
    have h3 : u ≤ t * z := (div_le_iff₀ hz).1 ht.1
    simp only
    rw [ramp'_of_nonpos hN0 (by linarith)]; ring

theorem wU_eq {u z : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ N) (hz : 0 < z) (huz : u ≤ N * z) :
    wU N u z = u * (u / z) ^ N := by
  unfold wU wc
  rw [cut_int hN hu hu1 hz huz]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : z * (u / z) ^ (n + 2) = u * (u / z) ^ (n + 1) := by
    rw [pow_succ (u / z) (n + 1)]; field_simp
  rw [e]; push_cast
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

theorem wZ_eq {u z : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ N) (hz : 0 < z) (huz : u ≤ N * z) :
    wZ N u z = N / (N + 2) * (u * (u / z) ^ N * (u / z)) := by
  have e1 : wZ N u z = ∫ t in (0 : ℝ)..N, (N : ℝ) * (N + 1) / 2 * t ^ N
      * (2 * N * ramp' N (u - t * z)) := by
    unfold wZ wc
    refine integral_congr fun t _ => ?_
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  rw [e1, cut_int hN hu hu1 hz huz]
  have e : z * (u / z) ^ (N + 2) = u * (u / z) ^ (N + 1) := by
    rw [pow_succ (u / z) (N + 1)]; field_simp
  rw [e, pow_succ]
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  have : (N : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

end
end Lower
