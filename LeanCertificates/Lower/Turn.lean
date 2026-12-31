import Mathlib

/-!
# One turn, as a scalar estimate (Appendix C2)

`u` is the old overshoot still to be removed and `z` the new distance (plus an offset `η`). While
`u > 0` a step `h` is `u ↦ u - h (a + g)`, `z ↦ z + h a k u/z - h f` with `a = A u (u/z)^N`.
The wall alone never decreases `k u² + z²` and increases it by at most `(h a)² (1 + (u/z)²)`.
-/

namespace Lower

/-- Constants of a turn and the inequalities between them. `R` bounds the overshoot, `Z` the new
coordinate, `γ ≤ g ≤ g₁` and `0 ≤ f ≤ m` are the other forces, `h ≤ K (s + σ)` is the bound on a
step at elapsed time `s`, `ω` bounds `h a` and `T₀` the duration. -/
structure TurnC (N : ℕ) (A R Z η γ g₁ m K σ ω u₁ a₁ T₀ : ℝ) : Prop where
  N1 : 1 ≤ N
  A0 : 0 < A
  R1 : 1 ≤ R
  Z0 : 0 < Z
  η0 : 0 < η
  γ0 : 0 < γ
  γg : γ ≤ g₁
  m0 : 0 ≤ m
  K0 : 0 ≤ K
  σ0 : 0 < σ
  ω1 : ω ≤ 1
  hω : 2 * R * K ≤ ω * N
  u0 : 0 < u₁
  hu₁ : u₁ * m ≤ γ * η
  ha₁ : a₁ ≤ A * u₁ * (u₁ / Z) ^ N
  a0 : 0 < a₁
  ha₂ : 2 * R * m ≤ a₁ * η
  hT : R / a₁ + u₁ / γ ≤ T₀
  hK : K * (T₀ + σ) ≤ 1

variable {N : ℕ} {A R Z η γ g₁ m K σ ω u₁ a₁ T₀ : ℝ}

/-- Upper estimate of the remaining time as a function of `u`. -/
noncomputable def left (γ u₁ a₁ u : ℝ) : ℝ := u / a₁ + min u u₁ / γ

/-- Error constant of the ordinary forces in the energy. -/
noncomputable def C₁ (R Z η g₁ m : ℝ) : ℝ := 2 * (R + 1) * g₁ + g₁ ^ 2 + 2 * (Z + R / η) * m + m ^ 2

structure TurnI (N : ℕ) (A R Z η γ g₁ m σ ω u₁ a₁ T₀ E₀ u₀ s u z : ℝ) : Prop where
  upos : 0 < u
  uR : u ≤ R
  zη : η ≤ z
  zZ : z ≤ Z
  s0 : 0 ≤ s
  slope : (s + σ) * (N / (2 * R)) * (A * u * (u / z) ^ N) ≤ 1
  time : s + left γ u₁ a₁ u ≤ T₀
  en : |(N / (N + 2) : ℝ) * u ^ 2 + z ^ 2 - E₀|
    ≤ ω * (1 + (R / η) ^ 2) * (u₀ - u) + C₁ R Z η g₁ m * s

set_option maxHeartbeats 1000000 in
theorem turn_step (c : TurnC N A R Z η γ g₁ m K σ ω u₁ a₁ T₀) {E₀ u₀ s u z : ℝ}
    (i : TurnI N A R Z η γ g₁ m σ ω u₁ a₁ T₀ E₀ u₀ s u z)
    {h g f : ℝ} (hh : 0 ≤ h) (hhK : h ≤ K * (s + σ)) (hg : γ ≤ g) (hg1 : g ≤ g₁) (hf : 0 ≤ f)
    (hfm : f ≤ m) {a u' z' : ℝ} (ha : a = A * u * (u / z) ^ N) (hu' : u' = u - h * (a + g))
    (hz' : z' = z + h * a * (N / (N + 2)) * (u / z) - h * f) (hzη : η ≤ z')
    (hE : E₀ + ω * (1 + (R / η) ^ 2) * (u₀ + 1 + g₁) + C₁ R Z η g₁ m * (T₀ + K * (T₀ + σ)) ≤ Z ^ 2) :
    s ≤ T₀ ∧ -(ω + K * (T₀ + σ) * g₁) ≤ u' ∧
    |(N / (N + 2) : ℝ) * u' ^ 2 + z' ^ 2 - E₀|
      ≤ ω * (1 + (R / η) ^ 2) * (u₀ - u') + C₁ R Z η g₁ m * (s + h) ∧
    (0 < u' → TurnI N A R Z η γ g₁ m σ ω u₁ a₁ T₀ E₀ u₀ (s + h) u' z') := by
  obtain ⟨cN, cA, cR, cZ, cη, cγ, cγg, cm, cK, cσ, cω1, cω, cu0, cu₁, ca₁, ca0, ca₂, cT, chK⟩ := c
  obtain ⟨iu, iR, iη, iZ, is, isl, it, ie⟩ := i
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast cN
  have hz : 0 < z := by linarith
  have hR0 : 0 < R := by linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hg0 : 0 < g := by linarith
  have hleft : 0 ≤ left γ u₁ a₁ u := by
    unfold left; have := le_min iu.le cu0.le; positivity
  have hsT : s ≤ T₀ := by linarith
  have hhT : h ≤ K * (T₀ + σ) := hhK.trans (by gcongr)
  have hh1 : h ≤ 1 := hhT.trans chK
  rw [← ha] at isl
  -- `h a` is small
  set p := h * a with hp
  have hp0 : 0 ≤ p := by positivity
  have hpω : p ≤ ω := by
    have h1 : N * ((s + σ) * a) ≤ 2 * R := by
      have := mul_le_mul_of_nonneg_right isl (by positivity : 0 ≤ 2 * R)
      rw [one_mul] at this
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h2 : N * p ≤ N * ω := by
      calc N * p ≤ N * (K * (s + σ) * a) := by rw [hp]; gcongr
        _ = K * (N * ((s + σ) * a)) := by ring
        _ ≤ K * (2 * R) := by gcongr
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hω0 : 0 ≤ ω := hp0.trans hpω
  set k : ℝ := N / (N + 2) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; linarith
  set U := u / z with hU
  have hU0 : 0 ≤ U := by positivity
  have hU1 : U ≤ R / η := by rw [hU]; gcongr
  have hzU : z * U = u := by rw [hU]; field_simp
  have hg10 : 0 ≤ g₁ := by linarith
  have hug : u - u' = p + h * g := by rw [hu', hp]; ring
  have hT0 : 0 ≤ T₀ := is.trans hsT
  have hhg : h * g ≤ K * (T₀ + σ) * g₁ := by gcongr
  have hhg1 : h * g ≤ g₁ := by nlinarith
  have hhg0 : 0 ≤ h * g := by positivity
  have hen : |k * u' ^ 2 + z' ^ 2 - E₀|
      ≤ ω * (1 + (R / η) ^ 2) * (u₀ - u') + C₁ R Z η g₁ m * (s + h) := by
    have e1 : k * u' ^ 2 + z' ^ 2 = k * u ^ 2 + z ^ 2 + p ^ 2 * (k + k ^ 2 * U ^ 2)
        + (k * (-(2 * (u - p) * (h * g)) + (h * g) ^ 2) - 2 * (z + p * k * U) * (h * f)
          + (h * f) ^ 2) := by
      have : z' = z + p * k * U - h * f := hz'
      have h2 : u' = u - p - h * g := by linarith
      rw [this, h2, ← hzU]; ring
    have h3 : p ^ 2 * (k + k ^ 2 * U ^ 2) ≤ ω * (1 + (R / η) ^ 2) * (u - u') := by
      have h4 : k + k ^ 2 * U ^ 2 ≤ 1 + (R / η) ^ 2 := by
        have : k ^ 2 * U ^ 2 ≤ 1 * (R / η) ^ 2 := by
          gcongr; exact pow_le_one₀ hk0 hk1
        linarith
      calc p ^ 2 * (k + k ^ 2 * U ^ 2) ≤ (ω * p) * (1 + (R / η) ^ 2) := by
            rw [sq p]; gcongr
        _ ≤ (ω * (u - u')) * (1 + (R / η) ^ 2) := by gcongr; linarith
        _ = _ := by ring
    have h3' : 0 ≤ p ^ 2 * (k + k ^ 2 * U ^ 2) := by positivity
    have hhf0 : 0 ≤ h * f := by positivity
    have hhf : h * f ≤ h * m := by gcongr
    have hhgh : h * g ≤ h * g₁ := by gcongr
    have hup : |u - p| ≤ R + 1 := by rw [abs_le]; constructor <;> linarith
    have hpk : p * k * U ≤ R / η := by
      calc p * k * U ≤ 1 * 1 * (R / η) := by gcongr; exact hpω.trans cω1
        _ = _ := by ring
    have hpk0 : 0 ≤ p * k * U := by positivity
    have b1 : |k * (-(2 * (u - p) * (h * g)) + (h * g) ^ 2)| ≤ (2 * (R + 1) * g₁ + g₁ ^ 2) * h := by
      rw [abs_mul, abs_of_nonneg hk0]
      calc k * |(-(2 * (u - p) * (h * g)) + (h * g) ^ 2)|
          ≤ 1 * (2 * (R + 1) * (h * g₁) + h * g₁ ^ 2) := by
            gcongr
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hhg0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
              gcongr
            · rw [abs_of_nonneg (by positivity), mul_pow, sq h]
              calc h * h * g ^ 2 ≤ h * 1 * g₁ ^ 2 := by gcongr
                _ = _ := by ring
        _ = _ := by ring
    have b2 : 2 * (z + p * k * U) * (h * f) ≤ 2 * (Z + R / η) * m * h := by
      calc 2 * (z + p * k * U) * (h * f) ≤ 2 * (Z + R / η) * (h * m) := by gcongr
        _ = _ := by ring
    have b2' : 0 ≤ 2 * (z + p * k * U) * (h * f) := by positivity
    have b3 : (h * f) ^ 2 ≤ m ^ 2 * h := by
      rw [mul_pow, sq h]
      calc h * h * f ^ 2 ≤ h * 1 * m ^ 2 := by gcongr
        _ = _ := by ring
    have b3' := sq_nonneg (h * f)
    have hRη : 0 ≤ 2 * (Z + R / η) * m * h := by positivity
    have hm2 : 0 ≤ m ^ 2 * h := by positivity
    rw [e1]
    rw [abs_le] at ie b1 ⊢
    unfold C₁ at ie ⊢
    constructor <;> linarith
  refine ⟨hsT, by linarith, hen, fun hu'0 => ?_⟩
  have hu'u : u' ≤ u := by linarith
  have hγh : h * γ ≤ u - u' := by rw [hug]; nlinarith
  have hC : 0 ≤ C₁ R Z η g₁ m := by unfold C₁; positivity
  have hz'0 : 0 < z' := by linarith
  -- lower bound of the slope away from zero
  have ha₁ : u₁ ≤ u → a₁ ≤ a := fun h1 => ca₁.trans (by rw [ha, hU]; gcongr)
  refine ⟨hu'0, by linarith, hzη, ?_, by linarith, ?_, ?_, hen⟩
  · -- upper bound of `z`
    have h1 := (abs_le.1 hen).2
    have h2 : 0 ≤ k * u' ^ 2 := by positivity
    have h3 : ω * (1 + (R / η) ^ 2) * (u₀ - u') ≤ ω * (1 + (R / η) ^ 2) * (u₀ + 1 + g₁) := by
      gcongr; linarith
    have h4 : C₁ R Z η g₁ m * (s + h) ≤ C₁ R Z η g₁ m * (T₀ + K * (T₀ + σ)) := by gcongr
    exact le_of_sq_le_sq (by linarith) cZ.le
  · -- the slope decays
    set X := h * a * (N / (2 * R)) with hX
    have hX0 : 0 ≤ X := by positivity
    have hN0 : (0 : ℝ) < N := by linarith
    have r1 : u' / u ≤ Real.exp (-(h * (a + g) / u)) := by
      have : u' / u = -(h * (a + g) / u) + 1 := by rw [hu']; field_simp; ring
      rw [this]; exact Real.add_one_le_exp _
    have r2 : z / z' ≤ Real.exp (h * m / η) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have h1 : z ≤ z' + h * m := by
        have h2 : 0 ≤ p * k * U := by positivity
        have h3 : h * f ≤ h * m := by gcongr
        have : z' = z + p * k * U - h * f := hz'
        linarith
      have h2 : h * m / z' ≤ h * m / η := by gcongr
      have h3 : z / z' ≤ (z' + h * m) / z' := by gcongr
      rw [add_div, div_self hz'0.ne'] at h3; linarith
    have key : m / η + a / (2 * R) ≤ (a + g) / u := by
      rcases le_or_gt u₁ u with h1 | h1
      · have h2 := ha₁ h1
        have h3 : m / η ≤ a / (2 * R) := by
          rw [div_le_div_iff₀ cη (by positivity)]
          calc m * (2 * R) ≤ a₁ * η := by linarith
            _ ≤ a * η := by gcongr
        calc m / η + a / (2 * R) ≤ a / (2 * R) + a / (2 * R) := by linarith
          _ = a / R := by field_simp; ring
          _ ≤ (a + g) / u := by gcongr; linarith
      · have h3 : m / η ≤ g / u := by
          rw [div_le_div_iff₀ cη iu]
          calc m * u ≤ m * u₁ := by gcongr
            _ ≤ γ * η := by linarith
            _ ≤ g * η := by gcongr
        have h4 : a / (2 * R) ≤ a / u := by gcongr; linarith
        rw [add_div]; linarith
    have h5 : A * u' * (u' / z') ^ N ≤ a * Real.exp (-X) := by
      have e : A * u' * (u' / z') ^ N = a * ((u' / u) ^ (N + 1) * (z / z') ^ N) := by
        rw [ha]
        have hz'n := hz'0.ne'
        have hun := iu.ne'
        have hzn := hz.ne'
        rw [div_pow, div_pow, div_pow, div_pow, pow_succ, pow_succ]; field_simp
      rw [e]
      gcongr
      calc (u' / u) ^ (N + 1) * (z / z') ^ N
          ≤ Real.exp (-(h * (a + g) / u)) ^ (N + 1) * Real.exp (h * m / η) ^ N := by gcongr
        _ = Real.exp ((N + 1) * (-(h * (a + g) / u)) + N * (h * m / η)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; rfl
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            have h6 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ N * h)
            have h7 : 0 ≤ h * (a + g) / u := by positivity
            have e1 : N * h * (m / η + a / (2 * R)) = N * (h * m / η) + X := by
              rw [hX]; ring
            have e2 : N * h * ((a + g) / u) = N * (h * (a + g) / u) := by ring
            rw [e1, e2] at h6
            linarith
    calc (s + h + σ) * (N / (2 * R)) * (A * u' * (u' / z') ^ N)
        ≤ (s + h + σ) * (N / (2 * R)) * (a * Real.exp (-X)) := by gcongr
      _ = ((s + σ) * (N / (2 * R)) * a + X) * Real.exp (-X) := by rw [hX]; ring
      _ ≤ (1 + X) * Real.exp (-X) := by gcongr
      _ ≤ Real.exp X * Real.exp (-X) := by gcongr; linarith [Real.add_one_le_exp X]
      _ = 1 := by rw [← Real.exp_add]; simp
  · -- remaining time
    have hpu : p ≤ u - u' := by linarith
    unfold left at it ⊢
    rcases le_or_gt u₁ u with h1 | h1
    · have h2 : h ≤ (u - u') / a₁ := by
        rw [le_div_iff₀ ca0]
        exact (mul_le_mul_of_nonneg_left (ha₁ h1) hh).trans hpu
      have h3 : min u' u₁ / γ ≤ min u u₁ / γ := by gcongr
      rw [sub_div] at h2; linarith
    · have h2 : h ≤ (u - u') / γ := by rw [le_div_iff₀ cγ]; exact hγh
      have h3 : u' / a₁ ≤ u / a₁ := by gcongr
      rw [min_eq_left h1.le] at it
      rw [min_eq_left (by linarith)]
      rw [sub_div] at h2; linarith

theorem exists_pow_ge (X : ℝ) : ∃ j : ℕ, 1 ≤ j ∧ X * j ≤ 2 ^ j := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h2 := (h.const_mul |X|)
  rw [mul_zero] at h2
  obtain ⟨j, h3, h4⟩ := ((h2.eventually_le_const one_pos).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨j, h4, ?_⟩
  rw [pow_one, mul_div_assoc', div_le_one (by positivity)] at h3
  exact (mul_le_mul_of_nonneg_right (le_abs_self X) (by positivity)).trans h3

set_option maxHeartbeats 2000000 in
/-- All constants of the turn can be chosen, with arbitrarily small errors. `C` is the constant
of the clock tests, `n` the number of their scales. -/
theorem turn_params {R Z η γ g₁ m C θ Ns : ℝ} (hR : 1 ≤ R) (hZ : 0 < Z) (hη : 0 < η) (hγ : 0 < γ)
    (hg : γ ≤ g₁) (hm : 0 ≤ m) (hC : 1 ≤ C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ (N n : ℕ) (A ω u₁ a₁ T₀ : ℝ), 1 ≤ n ∧ Ns ≤ N ∧
      TurnC N A R Z η γ g₁ m (C * √n) (1 / (C * n) * (1 / 2) ^ n) ω u₁ a₁ T₀ ∧ 0 ≤ ω ∧ ω ≤ θ ∧
      0 ≤ T₀ ∧ T₀ + C * √n * (T₀ + 1 / (C * n) * (1 / 2) ^ n) ≤ θ ∧ T₀ < 1 / (C * n) ∧
      (1 / (C * n) * (1 / 2) ^ n) * (N / (2 * R)) * (A * R * (R / η) ^ N) ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have hC0 : 0 < C := by linarith
  set B := R + 1 / γ with hB
  have hB0 : 0 < B := by positivity
  set e : ℝ := min (θ / (2 * R)) (θ / (2 * (B + 1))) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  set X : ℝ := |Ns| + m / (γ * η) + 2 * R * m / η + Z + 4 + R / η + 6 * C ^ 2 / e ^ 2
    + (6 * B * C + 1) + 2 * B / θ with hX
  have t1 := abs_nonneg Ns
  have t2 : 0 ≤ m / (γ * η) := by positivity
  have t3 : 0 ≤ 2 * R * m / η := by positivity
  have t4 : 0 ≤ R / η := by positivity
  have t5 : 0 ≤ 6 * C ^ 2 / e ^ 2 := by positivity
  have t6 : 0 ≤ 6 * B * C := by positivity
  have t7 : 0 ≤ 2 * B / θ := by positivity
  obtain ⟨j, hj, hjX⟩ := exists_pow_ge X
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set N : ℕ := 2 ^ j with hNdef
  have hNr : (N : ℝ) = 2 ^ j := by rw [hNdef]; push_cast; rfl
  have big : ∀ Y : ℝ, 0 ≤ Y → Y ≤ X → Y * j ≤ N := fun Y _ h2 => by
    rw [hNr]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans hjX
  have big' : ∀ Y : ℝ, 0 ≤ Y → Y ≤ X → Y ≤ N := fun Y h1 h2 =>
    (le_mul_of_one_le_right h1 hjr).trans (big Y h1 h2)
  have hN4 : (4 : ℝ) ≤ N := big' 4 (by norm_num) (by rw [hX]; linarith)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN4' : 4 ≤ N := by exact_mod_cast hN4
  have hNs : Ns ≤ N := (le_abs_self _).trans (big' _ t1 (by rw [hX]; linarith))
  have b2 := big' _ t2 (by rw [hX]; linarith)
  have b3 := big' _ t3 (by rw [hX]; linarith)
  have bZ := big' _ hZ.le (by rw [hX]; linarith)
  have b4 := big' _ t4 (by rw [hX]; linarith)
  have b5 := big _ t5 (by rw [hX]; linarith)
  have b6 := big (6 * B * C + 1) (by linarith) (by rw [hX]; linarith)
  have b7 := big' _ t7 (by rw [hX]; linarith)
  set n : ℕ := 6 * j * N with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnr : (n : ℝ) = 6 * j * N := by rw [hn]; push_cast; ring
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hhalf : (1 / 2 : ℝ) ^ n = 1 / (N : ℝ) ^ (6 * N) := by
    rw [hNr, ← pow_mul, div_pow, one_pow]; congr 2; rw [hn]; ring
  set σ : ℝ := 1 / (C * n) * (1 / 2) ^ n with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / (N : ℝ) ^ (6 * N) := by
    rw [hσ, hhalf]
    have : 1 / (C * n) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact mul_le_of_le_one_left (by positivity) this
  have hσ2 : σ ≤ 1 / (N : ℝ) ^ 2 := hσ1.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN1 (by omega)))
  set K : ℝ := C * √n with hK
  have hK0 : 0 ≤ K := by positivity
  have hKe : K ≤ e * N := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hK, mul_pow, Real.sq_sqrt (by positivity), hnr, mul_pow]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at b5
    nlinarith [mul_le_mul_of_nonneg_right b5 hN0.le]
  set T₀ : ℝ := B / (N : ℝ) ^ 2 with hT₀
  have hT00 : 0 ≤ T₀ := by positivity
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hKT : K * (T₀ + σ) ≤ θ / 2 := by
    calc K * (T₀ + σ) ≤ (e * N) * (B / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2) := by gcongr
      _ = e * (B + 1) / N := by field_simp
      _ ≤ e * (B + 1) := div_le_self (by positivity) hN1
      _ ≤ θ / (2 * (B + 1)) * (B + 1) := by gcongr; exact min_le_right _ _
      _ = θ / 2 := by field_simp
  have hTθ : T₀ ≤ θ / 2 := by
    rw [div_le_iff₀ hθ] at b7
    rw [hT₀, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨N, n, (N : ℝ) ^ (4 * N), 2 * R * K / N, 1 / (N : ℝ) ^ 2, (N : ℝ) ^ 2, T₀, hn1, hNs,
    ⟨by omega, by positivity, hR, hZ, hη, hγ, hg, hm, hK0, hσ0, ?_, ?_, by positivity, ?_, ?_,
      by positivity, ?_, ?_, ?_⟩, by positivity, ?_, hT00, by linarith, ?_, ?_⟩
  · refine le_trans ?_ hθ1
    rw [div_le_iff₀ hN0]
    calc 2 * R * K ≤ 2 * R * (e * N) := by gcongr
      _ ≤ 2 * R * (θ / (2 * R) * N) := by gcongr; exact min_le_left _ _
      _ = θ * N := by field_simp
  · rw [div_mul_cancel₀ _ hN0.ne']
  · rw [div_le_iff₀ (by positivity)] at b2
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    calc m ≤ N * (γ * η) := b2
      _ ≤ (N : ℝ) ^ 2 * (γ * η) := by gcongr
  · have h1 : 1 / (N : ℝ) ^ 3 ≤ 1 / (N : ℝ) ^ 2 / Z := by
      rw [div_div]; gcongr
      calc (N : ℝ) ^ 2 * Z ≤ (N : ℝ) ^ 2 * N := by gcongr
        _ = _ := by ring
    calc (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (N - 2) := pow_le_pow_right₀ hN1 (by omega)
      _ = (N : ℝ) ^ (4 * N) * (1 / (N : ℝ) ^ 2) * (1 / (N : ℝ) ^ 3) ^ N := by
          rw [div_pow, one_pow, ← pow_mul]
          field_simp
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ hη] at b3
    exact b3.trans (by gcongr)
  · rw [hT₀, hB]; apply le_of_eq; field_simp
  · linarith
  · rw [div_le_iff₀ hN0]
    calc 2 * R * K ≤ 2 * R * (e * N) := by gcongr
      _ ≤ 2 * R * (θ / (2 * R) * N) := by gcongr; exact min_le_left _ _
      _ = θ * N := by field_simp
  · rw [hT₀, div_lt_div_iff₀ (by positivity) (by positivity), hnr]
    nlinarith
  · calc σ * (N / (2 * R)) * ((N : ℝ) ^ (4 * N) * R * (R / η) ^ N)
        ≤ 1 / (N : ℝ) ^ (6 * N) * (N / (2 * R)) * ((N : ℝ) ^ (4 * N) * R * (N : ℝ) ^ N) := by gcongr
      _ = (N : ℝ) ^ (5 * N + 1) / (N : ℝ) ^ (6 * N) / 2 := by
          rw [show 5 * N + 1 = 4 * N + N + 1 by ring, pow_succ, pow_add]; field_simp
      _ ≤ 1 := by
          have : (N : ℝ) ^ (5 * N + 1) / (N : ℝ) ^ (6 * N) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ hN1 (by omega)
          linarith

end Lower
