import LeanCertificates.Lower.Mellin
import LeanCertificates.Lower.Masses

/-!
# The average gain `I(p) = ∫ log (1 - x + x²/2) x^(-1-p) dx`

`(1 - x + x²/2)(1 + x + x²/2) = 1 + x⁴/4` reduces the integral to two integrals of functions with
positive real part.
-/

open MeasureTheory Set Filter Topology

namespace Lower

noncomputable def kk (p x : ℝ) : ℝ := x ^ (-p) * ((x - 1) / Hq x)

/-- Closed form of `I(p)`. -/
noncomputable def Ig (p : ℝ) : ℝ := 2 ^ (-p / 2) * Real.pi / p
  * (1 / Real.sin (Real.pi * p / 4) - 2 * Real.cos (Real.pi * p / 4) / Real.sin (Real.pi * p))

theorem quartic {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun x : ℝ => x ^ (-p) * (x ^ 3 / (1 + x ^ 4 / 4))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (-p) * (x ^ 3 / (1 + x ^ 4 / 4))
        = 2 ^ (-p / 2) * (Real.pi / Real.sin (Real.pi * p / 4)) := by
  obtain ⟨h1, h2⟩ := mellin_real (p := p / 4) (c := 1 / 4) (by linarith) (by linarith) (by norm_num)
  have e : ∀ x ∈ Ioi (0 : ℝ), ((4 : ℝ) * x ^ ((4 : ℝ) - 1)) •
      ((x ^ (4 : ℝ)) ^ (-(p / 4)) * (1 / 4 / (1 + 1 / 4 * x ^ (4 : ℝ))))
      = x ^ (-p) * (x ^ 3 / (1 + x ^ 4 / 4)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [← Real.rpow_mul hx0.le, show (4 : ℝ) * -(p / 4) = -p by ring,
      show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; simp only [smul_eq_mul]; field_simp
  constructor
  · have h3 := (integrableOn_Ioi_comp_rpow_iff (fun x : ℝ => x ^ (-(p / 4)) * (1 / 4 / (1 + 1 / 4 * x)))
      (p := 4) (by norm_num)).2 h1
    refine IntegrableOn.congr_fun h3 (fun x hx => ?_) measurableSet_Ioi
    have := e x hx
    simpa [abs_of_pos] using this
  · rw [← setIntegral_congr_fun measurableSet_Ioi e,
      integral_comp_rpow_Ioi_of_pos (g := fun x : ℝ => x ^ (-(p / 4)) * (1 / 4 / (1 + 1 / 4 * x)))
        (by norm_num), h2, Real.Gamma_mul_Gamma_one_sub]
    have q1 : ((1 : ℝ) / 4) ^ (p / 4) = 2 ^ (-p / 2) := by
      have : (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) := by rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [this, ← Real.rpow_mul (by norm_num), show (-2 : ℝ) * (p / 4) = -p / 2 by ring]
    rw [q1, show Real.pi * (p / 4) = Real.pi * p / 4 by ring]

theorem quadratic {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun x : ℝ => x ^ (-p) * ((1 + x) / (1 + x + x ^ 2 / 2))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (-p) * ((1 + x) / (1 + x + x ^ 2 / 2))
        = 2 ^ (-p / 2) * (2 * Real.cos (Real.pi * p / 4) * (Real.pi / Real.sin (Real.pi * p))) := by
  set c : ℂ := (1 + Complex.I) / 2 with hc
  have hre : c.re = 1 / 2 := by simp [hc]
  have him : c.im = 1 / 2 := by simp [hc]
  have h1 := mel_int hp hp1 (c := c) (by rw [hre]; norm_num)
  have h2 := mel_eq hp hp1 (c := c) (by rw [hre]; norm_num)
  have e : ∀ x ∈ Ioi (0 : ℝ), 2 * (mel p c x).re = x ^ (-p) * ((1 + x) / (1 + x + x ^ 2 / 2)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h3 : (c / (1 + c * (x : ℂ))).re = (1 + x) / (1 + x + x ^ 2 / 2) / 2 := by
      have hn : Complex.normSq (1 + c * (x : ℂ)) = 1 + x + x ^ 2 / 2 := by
        rw [Complex.normSq_apply]; simp [hre, him]; ring
      rw [Complex.div_re, hn]
      simp [hre, him]
      have : 0 < 1 + x + x ^ 2 / 2 := by positivity
      field_simp; ring
    unfold mel
    rw [Complex.re_ofReal_mul, h3]; ring
  have h3 : IntegrableOn (fun x => 2 * (mel p c x).re) (Ioi 0) := (h1.re).const_mul 2
  constructor
  · exact IntegrableOn.congr_fun h3 e measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
    have h4 : ∫ x in Ioi (0 : ℝ), (mel p c x).re = (∫ x in Ioi (0 : ℝ), mel p c x).re := integral_re h1
    rw [h4, h2, Complex.re_mul_ofReal, hc, cpow_quarter, Real.Gamma_mul_Gamma_one_sub]
    ring

theorem kk_int {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IntegrableOn (kk p) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), kk p x = p * Ig p := by
  obtain ⟨h1, h2⟩ := quartic hp hp1
  obtain ⟨h3, h4⟩ := quadratic hp hp1
  have e : ∀ x ∈ Ioi (0 : ℝ), x ^ (-p) * (x ^ 3 / (1 + x ^ 4 / 4))
      - x ^ (-p) * ((1 + x) / (1 + x + x ^ 2 / 2)) = kk p x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have a1 := Hq_pos x
    have a2 : 0 < 1 + x + x ^ 2 / 2 := by positivity
    have a3 : 1 + x ^ 4 / 4 = Hq x * (1 + x + x ^ 2 / 2) := by unfold Hq; ring
    unfold kk
    rw [a3, ← mul_sub]; congr 1
    field_simp
    unfold Hq; ring
  constructor
  · exact IntegrableOn.congr_fun (h1.sub h3) e measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_sub h1 h3, h2, h4]
    unfold Ig; field_simp

/-- The integrand in logarithmic coordinates. -/
noncomputable def gg (p s : ℝ) : ℝ := Real.exp (-p * s) * Real.log (Hq (Real.exp s))

theorem kk_line {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Integrable (fun s => Real.exp s * kk p (Real.exp s)) ∧
      ∫ s, Real.exp s * kk p (Real.exp s) = p * Ig p := by
  obtain ⟨h1, h2⟩ := kk_int hp hp1
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have h3 := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
    Real.exp_injective.injOn (kk p)
  have h4 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    Real.exp_injective.injOn (kk p)
  rw [himg] at h3 h4
  simp only [abs_of_pos (Real.exp_pos _), smul_eq_mul, integrableOn_univ, setIntegral_univ] at h3 h4
  exact ⟨h3.1 h1, by rw [← h4, h2]⟩

theorem Hq_deriv (x : ℝ) : HasDerivAt Hq (x - 1) x :=
  (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv
    (by simp; ring)

theorem gg_deriv {p : ℝ} (hp : p ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => -(gg p s) / p) (gg p s - Real.exp s * kk p (Real.exp s) / p) s := by
  have h1 : HasDerivAt (fun s => Real.exp (-p * s)) (Real.exp (-p * s) * (-p * 1)) s :=
    ((hasDerivAt_id s).const_mul (-p)).exp
  have h2 : HasDerivAt (fun s => Real.log (Hq (Real.exp s)))
      ((Real.exp s - 1) * Real.exp s / Hq (Real.exp s)) s :=
    ((Hq_deriv _).comp s (Real.hasDerivAt_exp s)).log (Hq_pos _).ne'
  refine ((h1.mul h2).neg.div_const p).congr_deriv ?_
  have h3 : Real.exp s ^ (-p) = Real.exp (-p * s) := by rw [← Real.exp_mul]; congr 1; ring
  have := (Hq_pos (Real.exp s)).ne'
  unfold gg kk
  rw [h3]; field_simp; ring

theorem gg_bot {p : ℝ} (hp1 : p < 1) : Tendsto (gg p) atBot (𝓝 0) := by
  have h : Tendsto (fun s => 2 * Real.exp ((1 - p) * s)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (1 - p) * s) atBot atBot :=
      tendsto_id.const_mul_atBot (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_le_atBot (Real.log (1 / 2))] with s hs
  have h1 : Real.exp s ≤ 1 / 2 := by
    calc _ ≤ Real.exp (Real.log (1 / 2)) := Real.exp_le_exp.2 hs
      _ = _ := Real.exp_log (by norm_num)
  have h2 := Real.exp_pos s
  set x := Real.exp s
  have h3 : -(2 * x) ≤ Real.log (Hq x) := by
    have h4 : Real.log (1 - x) ≤ Real.log (Hq x) :=
      Real.log_le_log (by linarith) (by unfold Hq; nlinarith [sq_nonneg x])
    have h5 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - x)
    have h6 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have h4 : Real.log (Hq x) ≤ 0 := Real.log_nonpos (Hq_pos x).le (by unfold Hq; nlinarith)
  unfold gg
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonpos h4]
  calc _ ≤ Real.exp (-p * s) * (2 * x) := by gcongr; linarith
    _ = 2 * (Real.exp (-p * s) * Real.exp s) := by simp only [x]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem gg_top {p : ℝ} (hp : 0 < p) : Tendsto (gg p) atTop (𝓝 0) := by
  have h : Tendsto (fun s => 2 * (s ^ (1 : ℝ) * Real.exp (-p * s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 p hp).const_mul 2
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (Real.log 2), eventually_ge_atTop 0] with s hs hs0
  have h1 : 2 ≤ Real.exp s := by
    calc 2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 hs
  have h2 : 0 ≤ Real.log (Hq (Real.exp s)) := Real.log_nonneg (by unfold Hq; nlinarith)
  have h3 : Real.log (Hq (Real.exp s)) ≤ 2 * s := by
    calc _ ≤ Real.log (Real.exp s ^ 2) := Real.log_le_log (Hq_pos _) (by unfold Hq; nlinarith)
      _ = _ := by rw [Real.log_pow, Real.log_exp]; norm_num
  unfold gg
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h2, Real.rpow_one]
  calc _ ≤ Real.exp (-p * s) * (2 * s) := by gcongr
    _ = _ := by ring

theorem gg_cont (p : ℝ) : Continuous (gg p) := by
  unfold gg
  have : Continuous fun s => Hq (Real.exp s) := by unfold Hq; fun_prop
  exact (by fun_prop : Continuous fun s => Real.exp (-p * s)).mul (this.log fun s => (Hq_pos _).ne')

/-- **The gain over a large window.** -/
theorem gain_window {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ a b, a ≤ -S → S ≤ b → |(∫ s in a..b, gg p s) - Ig p| ≤ ε := by
  obtain ⟨h1, h2⟩ := kk_line hp hp1
  have h3 : Tendsto (fun x : ℝ × ℝ => ∫ s in x.1..x.2, Real.exp s * kk p (Real.exp s))
      (atBot ×ˢ atTop) (𝓝 (p * Ig p)) := by
    rw [← h2]; exact intervalIntegral_tendsto_integral h1 tendsto_fst tendsto_snd
  have h4 : Tendsto (fun x : ℝ × ℝ => (-(gg p x.2) / p - -(gg p x.1) / p)
      + (∫ s in x.1..x.2, Real.exp s * kk p (Real.exp s)) / p) (atBot ×ˢ atTop) (𝓝 (Ig p)) := by
    have a1 := ((gg_top hp).comp (tendsto_snd (f := (atBot : Filter ℝ)))).neg.div_const p
    have a2 := ((gg_bot hp1).comp (tendsto_fst (g := (atTop : Filter ℝ)))).neg.div_const p
    have := (a1.sub a2).add (h3.div_const p)
    simp only [neg_zero, zero_div, sub_zero, zero_add, mul_div_cancel_left₀ _ hp.ne'] at this
    exact this
  have e : ∀ a b : ℝ, ∫ s in a..b, gg p s = (-(gg p b) / p - -(gg p a) / p)
      + (∫ s in a..b, Real.exp s * kk p (Real.exp s)) / p := by
    intro a b
    have i1 := (gg_cont p).intervalIntegrable (μ := volume) a b
    have i2 := (h1.intervalIntegrable (a := a) (b := b)).div_const p
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun s _ => gg_deriv hp.ne' s) (i1.sub i2)
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_div] at this
    linarith
  have h5 := (Metric.tendsto_nhds.1 h4) ε hε
  rw [Filter.eventually_prod_iff] at h5
  obtain ⟨pa, hpa, pb, hpb, h6⟩ := h5
  obtain ⟨A, hA⟩ := eventually_atBot.1 hpa
  obtain ⟨B, hB⟩ := eventually_atTop.1 hpb
  refine ⟨max 0 (max (-A) B), le_max_left _ _, fun a b ha hb => ?_⟩
  have m1 : -A ≤ max 0 (max (-A) B) := (le_max_left _ _).trans (le_max_right _ _)
  have m2 : B ≤ max 0 (max (-A) B) := (le_max_right _ _).trans (le_max_right _ _)
  have := h6 (hA a (by linarith)) (hB b (by linarith))
  rw [e, ← Real.dist_eq]; exact this.le

/-- **The gain is positive exactly up to `p = 2/3`.** -/
theorem Ig_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 2 / 3) : 0 < Ig p := by
  have hπ := Real.pi_pos
  set a := Real.pi * p / 4 with ha
  have a0 : 0 < a := by positivity
  have a1 : a < Real.pi / 6 := by rw [ha]; nlinarith
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 : 1 / 2 < Real.cos (2 * a) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have e : Real.sin (Real.pi * p) = 4 * Real.sin a * Real.cos a * Real.cos (2 * a) := by
    rw [show Real.pi * p = 2 * (2 * a) by rw [ha]; ring, Real.sin_two_mul, Real.sin_two_mul]; ring
  have h1 : 1 / Real.sin a - 2 * Real.cos a / Real.sin (Real.pi * p)
      = (2 * Real.cos (2 * a) - 1) / (2 * Real.sin a * Real.cos (2 * a)) := by
    rw [e]; field_simp; ring
  unfold Ig
  rw [← ha, h1]
  have : 0 < 2 * Real.cos (2 * a) - 1 := by linarith
  have : 0 < Real.cos (2 * a) := by linarith
  positivity

end Lower
#print axioms Lower.gain_window
#print axioms Lower.Ig_pos
