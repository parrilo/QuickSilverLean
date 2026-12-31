import Mathlib

/-! # The Mellin transform of `c / (1 + c x)` for `Re c > 0` -/

open MeasureTheory Set Filter Topology

namespace Lower

theorem mellin_real {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (-p) * (c / (1 + c * x))) (Ioi 0) ∧
      ∫ x : ℝ in Ioi 0, x ^ (-p) * (c / (1 + c * x)) = c ^ p * (Real.Gamma p * Real.Gamma (1 - p)) := by
  let f : ℝ → ℝ → ℝ := fun x t => x ^ (-p) * (c * Real.exp (-(1 + c * x) * t))
  have hmeas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [f, Function.uncurry_def]
    fun_prop
  have hf : ∀ x t : ℝ, f x t = c * Real.exp (-t) * (x ^ (-p) * Real.exp (-(c * t * x))) := by
    intro x t
    simp only [f]
    rw [show -(1 + c * x) * t = -t + -(c * t * x) by ring, Real.exp_add]; ring
  have hint : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun x => f x t) (Ioi 0) ∧
      ∫ x in Ioi 0, f x t = c ^ p * Real.Gamma (1 - p) * (Real.exp (-t) * t ^ (p - 1)) := by
    intro t ht
    have ht1 : (0 : ℝ) < t := ht
    have ht0 : 0 < c * t := mul_pos hc ht
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - p) (by linarith) ht0
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -p) (b := c * t)
      (by linarith) one_pos ht0
    rw [show (1 - p - 1 : ℝ) = -p by ring] at h1
    simp only [Real.rpow_one, neg_mul] at h2
    simp only [hf]
    constructor
    · exact Integrable.const_mul h2 _
    · rw [integral_const_mul, h1, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
        show -(1 - p) = p - 1 by ring, Real.mul_rpow hc.le ht1.le, Real.rpow_sub_one hc.ne']
      field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), ∀ t, ‖f x t‖ = f x t := fun x hx t =>
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (by positivity))
  have hprod : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (hint t ht).1)
    · have h1 : IntegrableOn (fun t => c ^ p * Real.Gamma (1 - p) * (Real.exp (-t) * t ^ (p - 1)))
          (Ioi 0) := Integrable.const_mul (Real.GammaIntegral_convergent hp) _
      refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
      simp only [Function.uncurry_def]
      rw [← (hint t ht).2]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hpos x hx t).symm
  have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f x t = x ^ (-p) * (c / (1 + c * x)) := by
    intro x hx
    have h0 : 0 < 1 + c * x := by have := mul_pos hc hx; linarith
    simp only [f]
    rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    rw [neg_div_neg_eq]; field_simp
  constructor
  · exact hprod.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun x hx => hinner x hx))
  · rw [← setIntegral_congr_fun measurableSet_Ioi hinner, integral_integral_swap hprod,
      setIntegral_congr_fun measurableSet_Ioi fun t ht => (hint t ht).2, integral_const_mul,
      ← Real.Gamma_eq_integral hp]
    ring

noncomputable def mel (p : ℝ) (c : ℂ) (x : ℝ) : ℂ := ((x ^ (-p) : ℝ) : ℂ) * (c / (1 + c * x))

theorem norm_den {e x : ℝ} {c : ℂ} (hx : 0 < x) (_he : 0 ≤ e) (hc : e ≤ c.re) :
    1 + e * x ≤ ‖1 + c * (x : ℂ)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp; nlinarith

theorem mel_meas (p : ℝ) (c : ℂ) : Measurable (mel p c) := by unfold mel; fun_prop

theorem mel_int {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (mel p c) (Ioi 0) := by
  have h := (mellin_real hp hp1 hc).1
  refine (Integrable.const_mul h (‖c‖ / c.re)).mono' (mel_meas p c).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
  have hx0 : (0 : ℝ) < x := hx
  have h1 := norm_den hx0 hc.le le_rfl
  have h2 : 0 < 1 + c.re * x := by positivity
  have h3 : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx0 _
  unfold mel
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h3.le]
  calc x ^ (-p) * (‖c‖ / ‖1 + c * (x : ℂ)‖) ≤ x ^ (-p) * (‖c‖ / (1 + c.re * x)) := by gcongr
    _ = _ := by field_simp

theorem mel_diff {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    DifferentiableOn ℂ (fun c => ∫ x in Ioi (0 : ℝ), mel p c x) {c | 0 < c.re} := by
  intro c hc
  have hc' : 0 < c.re := hc
  set e := c.re / 2 with he
  have he0 : 0 < e := by positivity
  have hball : ∀ d ∈ Metric.ball c e, e ≤ d.re := by
    intro d hd
    have h1 : |(d - c).re| ≤ ‖d - c‖ := Complex.abs_re_le_norm _
    rw [Metric.mem_ball, dist_eq_norm] at hd
    have h2 := (abs_le.1 (h1.trans hd.le)).1
    simp at h2; linarith
  have h := (mellin_real hp hp1 he0).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun c x => mel p c x) (F' := fun c x => ((x ^ (-p) : ℝ) : ℂ) * (1 / (1 + c * x) ^ 2))
    (bound := fun x => 1 / e * (x ^ (-p) * (e / (1 + e * x)))) (Metric.ball_mem_nhds c he0)
    (Eventually.of_forall fun d => (mel_meas p d).aestronglyMeasurable) (mel_int hp hp1 hc)
    (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx d hd => ?_))
    (Integrable.const_mul h _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx d hd => ?_))).2.differentiableAt.differentiableWithinAt
  · have hx0 : (0 : ℝ) < x := hx
    have h1 := norm_den hx0 he0.le (hball d hd)
    have h2 : 1 ≤ 1 + e * x := by nlinarith
    have h3 : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx0 _
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h3.le, norm_one]
    calc x ^ (-p) * (1 / ‖1 + d * (x : ℂ)‖ ^ 2) ≤ x ^ (-p) * (1 / (1 + e * x)) := by
          have : 1 + e * x ≤ ‖1 + d * (x : ℂ)‖ ^ 2 := by nlinarith
          gcongr
      _ = _ := by field_simp
  · have hx0 : (0 : ℝ) < x := hx
    have h1 := norm_den hx0 he0.le (hball d hd)
    have hne : (1 + d * (x : ℂ)) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; nlinarith
    have h2 : HasDerivAt (fun d : ℂ => 1 + d * (x : ℂ)) (1 * (x : ℂ)) d :=
      ((hasDerivAt_id d).mul_const (x : ℂ)).const_add 1
    refine (((hasDerivAt_id d).div h2 hne).const_mul ((x ^ (-p) : ℝ) : ℂ)).congr_deriv ?_
    simp only [id]
    congr 2; ring

/-- The formula for all `c` in the right half plane. -/
theorem mel_eq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {c : ℂ} (hc : 0 < c.re) :
    ∫ x in Ioi (0 : ℝ), mel p c x = c ^ (p : ℂ) * ((Real.Gamma p * Real.Gamma (1 - p) : ℝ) : ℂ) := by
  have hopen : IsOpen {c : ℂ | 0 < c.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {c : ℂ | 0 < c.re} := convex_halfSpace_re_gt 0
  have h1 := (mel_diff hp hp1).analyticOnNhd hopen
  have h2 : AnalyticOnNhd ℂ (fun c : ℂ => c ^ (p : ℂ) * ((Real.Gamma p * Real.Gamma (1 - p) : ℝ) : ℂ))
      {c | 0 < c.re} := by
    refine DifferentiableOn.analyticOnNhd (fun d hd => ?_) hopen
    exact ((differentiableAt_id.cpow_const (Or.inl hd)).mul_const _).differentiableWithinAt
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hconv.isPreconnected
    (z₀ := 1) (by simp) ?_ hc
  have hreal : ∀ r : ℝ, 0 < r → ∫ x in Ioi (0 : ℝ), mel p r x
      = (r : ℂ) ^ (p : ℂ) * ((Real.Gamma p * Real.Gamma (1 - p) : ℝ) : ℂ) := by
    intro r hr
    rw [← Complex.ofReal_cpow hr.le, ← Complex.ofReal_mul, ← (mellin_real hp hp1 hr).2,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [mel]; push_cast; ring
  have hseq : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have h2 : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
      linarith
  exact hseq.frequently (Frequently.of_forall fun n => hreal _ (by positivity))

/-- Value at `c = (1+i)/2`. -/
theorem cpow_quarter (p : ℝ) : (((1 + Complex.I) / 2 : ℂ) ^ (p : ℂ)).re
    = 2 ^ (-p / 2) * Real.cos (Real.pi * p / 4) := by
  have h : ((1 + Complex.I) / 2 : ℂ) = ((2 ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
      * (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have : (√2 : ℝ) ≠ 0 := by positivity
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
    push_cast; field_simp
  have hpos : (0 : ℝ) < 2 ^ (-(1 / 2) : ℝ) := by positivity
  have harg := Complex.arg_mul_cos_add_sin_mul_I hpos (θ := Real.pi / 4)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm : ‖((1 + Complex.I) / 2 : ℂ)‖ = 2 ^ (-(1 / 2) : ℝ) := by
    rw [h, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [Complex.cpow_ofReal_re, hnorm, h, harg, ← Real.rpow_mul (by norm_num)]
  congr 2 <;> ring

end Lower
#print axioms Lower.mel_eq
#print axioms Lower.cpow_quarter
