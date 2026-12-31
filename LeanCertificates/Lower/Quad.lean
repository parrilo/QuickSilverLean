import LeanCertificates.Lower.Basic

/-!
# The quadratic tests

Scalar quadratics with curvatures `sin²θ/D` on an equally spaced grid of angles. If their average
final value is tiny, then the total stepsize is polynomially bounded, and removing few steps cannot
make the total small. Instead of derivatives at zero we evaluate the trigonometric polynomial at
an imaginary angle, where every factor is at least one.
-/

open Finset GD

namespace Lower

/-- One quadratic of curvature `c ≤ 1`, started at distance one. -/
theorem attains_quad {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Attains fun h => c / 2 * (h.map fun t => 1 - c * t).prod ^ 2 := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun x => c / 2 * x ^ 2, fun x => c * x,
    1, 0, ⟨fun x y => ?_, fun x y => ?_⟩, by simp, fun y => by positivity, by simp, fun h _ => ?_⟩
  · simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [mul_nonneg h0 (sq_nonneg (x - y))]
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · have : ∀ (h : List ℝ) (x : ℝ), run (fun x => c * x) x h = x * (h.map fun t => 1 - c * t).prod := by
      intro h
      induction h with
      | nil => simp [run]
      | cons t h ih => intro x; simp only [run, ih, List.map_cons, List.prod_cons, smul_eq_mul]; ring
    simp only [this, one_mul, le_refl]

/-! ### Trigonometric polynomials -/

/-- `f z = ∑_{k<2K+1} a_k e^{i(k-K)z}`. -/
def Trig (K : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.natDegree ≤ 2 * K ∧
    ∀ z, f z * Complex.exp (Complex.I * z) ^ K = p.eval (Complex.exp (Complex.I * z))

theorem Trig.mul {K L : ℕ} {f g : ℂ → ℂ} (hf : Trig K f) (hg : Trig L g) :
    Trig (K + L) fun z => f z * g z := by
  obtain ⟨p, h1, h2⟩ := hf
  obtain ⟨q, h3, h4⟩ := hg
  refine ⟨p * q, Polynomial.natDegree_mul_le.trans (by omega), fun z => ?_⟩
  rw [Polynomial.eval_mul, ← h2, ← h4]; ring

theorem trig_sin : Trig 1 Complex.sin := by
  refine ⟨Polynomial.C (Complex.I / 2) * (1 - Polynomial.X ^ 2), ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_mul_le.trans ?_
    have : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree
    simpa using this
  · have h : Complex.exp (-z * Complex.I) * Complex.exp (Complex.I * z) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have h' : Complex.exp (z * Complex.I) = Complex.exp (Complex.I * z) := by ring_nf
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.sin, h', pow_one]
    linear_combination (Complex.I / 2) * h

theorem trig_factor (c : ℂ) : Trig 2 fun z => 1 - c * Complex.sin z ^ 2 := by
  obtain ⟨p, h1, h2⟩ := trig_sin
  refine ⟨Polynomial.X ^ 2 - Polynomial.C c * p ^ 2, ?_, fun z => ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_X_pow_le 2).trans (by norm_num)) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have := Polynomial.natDegree_pow_le (p := p) (n := 2)
    rw [Polynomial.natDegree_C]; omega
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, ← h2]
    ring

theorem trig_prod (c : ℂ) (l : List ℝ) :
    Trig (2 * l.length) fun z => (l.map fun t : ℝ => 1 - c * t * Complex.sin z ^ 2).prod := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons t l ih =>
    have := (trig_factor (c * t)).mul ih
    simpa [mul_add, add_comm] using this

/-- Grid point `e^{2πij/N}`. -/
theorem eval_bound {p : Polynomial ℂ} {n N : ℕ} (hn : p.natDegree ≤ n) (hN : n < N) (hN0 : 0 < N)
    {σ : ℝ} (hσ : 0 ≤ σ) (h : ∑ j ∈ range N, ‖p.eval (Complex.exp (2 * Real.pi * Complex.I * (j / N)))‖ ^ 2
      ≤ N * σ ^ 2) (k : ℕ) (hk : k ≤ n) : ‖p.coeff k‖ ≤ σ := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ
  have hprim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0.ne'
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j / N)) = ζ ^ j := fun j => by
    rw [hζ, ← Complex.exp_natCast_mul]; congr 1; ring
  have hnorm : ‖ζ‖ = 1 := hprim.norm'_eq_one hN0.ne'
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0] at hnorm; simp at hnorm
  -- Fourier inversion on the grid
  have inv : (N : ℂ) * p.coeff k = ∑ j ∈ range N, p.eval (ζ ^ j) * (ζ⁻¹ ^ k) ^ j := by
    have e1 : ∀ j ∈ range N, p.eval (ζ ^ j) * (ζ⁻¹ ^ k) ^ j
        = ∑ i ∈ range (n + 1), p.coeff i * (ζ ^ i * ζ⁻¹ ^ k) ^ j := by
      intro j _
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · rw [← mul_pow, mul_inv_cancel₀ hζ0]; simp [mul_comm]
    · intro i hi hik
      rw [← Finset.mul_sum]
      have hne : ζ ^ i * ζ⁻¹ ^ k ≠ 1 := by
        intro h1
        rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at h1
        exact hik (hprim.pow_inj (by have := mem_range.1 hi; omega) (by omega) h1)
      have h2 : (ζ ^ i * ζ⁻¹ ^ k) ^ N = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm k, pow_mul, pow_mul, inv_pow,
          hprim.pow_eq_one]; simp
      have h3 := mul_geom_sum (ζ ^ i * ζ⁻¹ ^ k) N
      rw [h2, sub_self] at h3
      rw [(mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne), mul_zero]
    · intro h1; exact absurd (mem_range.2 (by omega)) h1
  have h1 : (N : ℝ) * ‖p.coeff k‖ ≤ ∑ j ∈ range N, ‖p.eval (ζ ^ j)‖ := by
    have := congrArg norm inv
    rw [norm_mul, Complex.norm_natCast] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, norm_pow, norm_inv, hnorm]; simp
  simp only [hpow] at h
  have h2 := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun j => ‖p.eval (ζ ^ j)‖)
  rw [card_range] at h2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h3 : (N * ‖p.coeff k‖) ^ 2 ≤ (N * σ) ^ 2 := by
    calc _ ≤ (∑ j ∈ range N, ‖p.eval (ζ ^ j)‖) ^ 2 := by gcongr
      _ ≤ _ := h2
      _ ≤ N * (N * σ ^ 2) := by gcongr
      _ = _ := by ring
  have h4 := abs_le_of_sq_le_sq h3 (by positivity)
  exact le_of_mul_le_mul_left ((le_abs_self _).trans h4) hNr

/-- Extrapolation to the imaginary angle `it`. -/
theorem trig_extrapolate {K N : ℕ} {f : ℂ → ℂ} (hf : Trig K f) (hN : 2 * K < N) {σ t : ℝ}
    (hσ : 0 ≤ σ) (ht : 0 ≤ t) (htK : t * K ≤ 1)
    (h : ∑ j ∈ range N, ‖f (2 * Real.pi * (j / N))‖ ^ 2 ≤ N * σ ^ 2) :
    ‖f (Complex.I * t)‖ ≤ (2 * K + 1) * σ * Real.exp 1 := by
  obtain ⟨p, h1, h2⟩ := hf
  have hb := eval_bound h1 hN (by omega) hσ (by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    have e := h2 (2 * Real.pi * (j / N))
    have e1 : Complex.exp (2 * Real.pi * Complex.I * (j / N))
        = Complex.exp (Complex.I * (2 * Real.pi * (j / N))) := by ring_nf
    have e2 : ‖Complex.exp (Complex.I * (2 * Real.pi * (j / N)))‖ = 1 := by
      have : Complex.I * (2 * Real.pi * (j / N)) = ((2 * Real.pi * (j / N) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [e1, ← e, norm_mul, norm_pow, e2, one_pow, mul_one])
  have e := h2 (Complex.I * t)
  have e1 : Complex.exp (Complex.I * (Complex.I * t)) = (Real.exp (-t) : ℝ) := by
    rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring_nf
  rw [e1] at e
  have hx1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : ‖p.eval ((Real.exp (-t) : ℝ) : ℂ)‖ ≤ (2 * K + 1) * σ := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h1)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ σ fun k hk => ?_).trans (by simp)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := pow_le_one₀ (n := k) (Real.exp_pos (-t)).le hx1
    nlinarith [hb k (by have := mem_range.1 hk; omega), norm_nonneg (p.coeff k)]
  rw [← e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_natCast_mul] at h3
  have h4 : Real.exp (K * -t) * Real.exp 1 ≥ 1 := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  calc _ ≤ ‖f (Complex.I * t)‖ * (Real.exp (K * -t) * Real.exp 1) := le_mul_of_one_le_right (norm_nonneg _) h4
    _ = ‖f (Complex.I * t)‖ * Real.exp (K * -t) * Real.exp 1 := by ring
    _ ≤ _ := by gcongr

theorem ofReal_list_prod (l : List ℝ) : ((l.prod : ℝ) : ℂ) = (l.map fun x : ℝ => (x : ℂ)).prod :=
  map_list_prod Complex.ofRealHom l

/-- The main estimate on step lists. -/
theorem steps_extrapolate {c : ℝ} (l : List ℝ) {N : ℕ}
    (hN : 4 * l.length + 2 < N) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) (htK : t * (2 * l.length + 1) ≤ 1)
    (h : ∑ j ∈ range N, (Real.sin (2 * Real.pi * (j / N)) *
      (l.map fun s => 1 - c * s * Real.sin (2 * Real.pi * (j / N)) ^ 2).prod) ^ 2 ≤ N * σ ^ 2) :
    Real.sinh t * |(l.map fun s => 1 + c * s * Real.sinh t ^ 2).prod|
      ≤ (4 * l.length + 3) * σ * Real.exp 1 := by
  have hT := (trig_sin.mul (trig_prod c l))
  have key := trig_extrapolate (N := N) hT (by omega) hσ ht (by push_cast; linarith) (by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    have e : Complex.sin (2 * Real.pi * (j / N)) * (l.map fun s : ℝ =>
        1 - (c : ℂ) * s * Complex.sin (2 * Real.pi * (j / N)) ^ 2).prod
        = ((Real.sin (2 * Real.pi * (j / N)) *
      (l.map fun s => 1 - c * s * Real.sin (2 * Real.pi * (j / N)) ^ 2).prod : ℝ) : ℂ) := by
      push_cast [List.map_map]
      congr 2
      rw [ofReal_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
      simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have e : Complex.sin (Complex.I * t) * (l.map fun s : ℝ =>
        1 - (c : ℂ) * s * Complex.sin (Complex.I * t) ^ 2).prod
      = Complex.I * ((Real.sinh t * (l.map fun s => 1 + c * s * Real.sinh t ^ 2).prod : ℝ) : ℂ) := by
    have h1 : Complex.sin (Complex.I * t) = Complex.I * (Real.sinh t : ℝ) := by
      rw [mul_comm, Complex.sin_mul_I]; push_cast; ring
    rw [h1, Complex.ofReal_mul, ofReal_list_prod, List.map_map, mul_assoc]
    congr 3
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp, mul_pow, Complex.I_sq]
    push_cast; ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sinh_nonneg_iff.2 ht)] at key
  refine key.trans (le_of_eq ?_)
  push_cast; ring

end Lower
