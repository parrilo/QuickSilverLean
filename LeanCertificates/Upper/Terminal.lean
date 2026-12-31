import LeanCertificates.Upper.Avg

/-!
# Paying for the last call of a word

A block with nominal size `b`, start `s`, energy `E` and output `Z` is compared with a point `y`
through `U(y) = 2 b F(y) + ‖s - y‖² - ‖Z - y‖² - E`, which has nonnegative average for fixed `y`.
`StopOK` collects what one stop of a rule has to satisfy, per unit probability.
-/

open scoped RealInnerProductSpace

namespace Rec

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ex_le {L : WLaw} {φ ψ : Draw → ℝ} (h0 : ∀ a ∈ L, 0 ≤ a.1) (h : ∀ d, φ d ≤ ψ d) :
    ex L φ ≤ ex L ψ := ex_mono h0 fun a _ => h a.2

/-- The comparison `U(y)` of a block. -/
def cmp (F : V → ℝ) (b : ℝ) (s : V) (E : ℝ) (Z y : V) : ℝ :=
  2 * b * F y + ‖s - y‖ ^ 2 - ‖Z - y‖ ^ 2 - E

/-- The primitive with allowance `d`, label `(t, c)` and comparison point `y`. -/
def lab (F : V → ℝ) (G : V → V) (b d t c : ℝ) (s : V) (E : ℝ) (Z y : V) : ℝ :=
  E - 2 * b * F Z - (1 - d) * b ^ 2 * ‖G Z‖ ^ 2 + t * cmp F b s E Z y + c * ‖Z - y‖ ^ 2

/-- `μ` uses of the child at the point `u ū + (1-u-y) m + y Y`. -/
structure Use where
  μ : ℝ
  u : ℝ
  y : ℝ

structure Use.Ok (p : Use) : Prop where
  μ0 : 0 ≤ p.μ
  u0 : 0 ≤ p.u
  y0 : 0 ≤ p.y
  m0 : p.u + p.y ≤ 1

/-- Requirement at one stop. The parent has label `(t, c)`, the last child `(t', c')` with total
multiplier `M`. `A` and `B` are the coefficients of the comparisons at the last internal point
and at the center, `A₀` the coefficient that defines the center, `lam` a multiplier common to
the rule, `σ` the payment to the external point and `ρ` the charge at the last internal point. -/
structure StopOK (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t c lam t' c' M A₀ A B σ ρ : ℝ) : Prop where
  sum : A + B = M - 1
  ex : ∃ p q : Use, p.Ok ∧ q.Ok ∧ p.μ + q.μ = M ∧
    t' * (p.μ * p.u + q.μ * q.u) ≤ A ∧
    t' * (p.μ * (1 - p.u - p.y) + q.μ * (1 - q.u - q.y)) ≤ B ∧
    t' * (p.μ * p.y + q.μ * q.y) ≤ t ∧
    ∀ δ u y : V, σ * ‖y‖ ^ 2 - ρ * ‖u‖ ^ 2 ≤ (A + B) * ‖δ‖ ^ 2 - 2 * (A - A₀) * ⟪δ, u⟫
      + c * ‖δ - y‖ ^ 2 + 2 * lam * A₀ * ⟪δ, y⟫
      - c' * (p.μ * ‖δ - (p.u • u + p.y • y)‖ ^ 2 + q.μ * ‖δ - (q.u • u + q.y • y)‖ ^ 2)

/-- Requirements at two endpoints can be mixed. -/
theorem StopOK.mix {t c lam t' c' M A₀ A B σ ρ N : ℝ} {A₀' A' B' σ' ρ' x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1)
    (h : ∃ p : Use, p.Ok ∧ p.μ = M ∧ t' * (p.μ * p.u) ≤ A ∧ t' * (p.μ * (1 - p.u - p.y)) ≤ B ∧
      t' * (p.μ * p.y) ≤ t ∧ A + B = M - 1 ∧ ∀ δ u y : V,
        σ * ‖y‖ ^ 2 - ρ * ‖u‖ ^ 2 ≤ (A + B) * ‖δ‖ ^ 2 - 2 * (A - A₀) * ⟪δ, u⟫
        + c * ‖δ - y‖ ^ 2 + 2 * lam * A₀ * ⟪δ, y⟫ - c' * (p.μ * ‖δ - (p.u • u + p.y • y)‖ ^ 2))
    (h' : ∃ p : Use, p.Ok ∧ p.μ = N ∧ t' * (p.μ * p.u) ≤ A' ∧ t' * (p.μ * (1 - p.u - p.y)) ≤ B' ∧
      t' * (p.μ * p.y) ≤ t ∧ A' + B' = N - 1 ∧ ∀ δ u y : V,
        σ' * ‖y‖ ^ 2 - ρ' * ‖u‖ ^ 2 ≤ (A' + B') * ‖δ‖ ^ 2 - 2 * (A' - A₀') * ⟪δ, u⟫
        + c * ‖δ - y‖ ^ 2 + 2 * lam * A₀' * ⟪δ, y⟫
        - c' * (p.μ * ‖δ - (p.u • u + p.y • y)‖ ^ 2)) :
    StopOK V t c lam t' c' ((1 - x) * M + x * N) ((1 - x) * A₀ + x * A₀') ((1 - x) * A + x * A')
      ((1 - x) * B + x * B') ((1 - x) * σ + x * σ') ((1 - x) * ρ + x * ρ') := by
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨q, hq, k1, k2, k3, k4, k5, k6⟩ := h'
  have hx : 0 ≤ 1 - x := by linarith
  refine ⟨by linear_combination (1 - x) * h5 + x * k5,
    ⟨(1 - x) * p.μ, p.u, p.y⟩, ⟨x * q.μ, q.u, q.y⟩, ⟨mul_nonneg hx hp.μ0, hp.u0, hp.y0, hp.m0⟩,
    ⟨mul_nonneg hx0 hq.μ0, hq.u0, hq.y0, hq.m0⟩, by simp only [h1, k1], ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h2 hx
    have := mul_le_mul_of_nonneg_left k2 hx0
    simp only; linarith
  · have := mul_le_mul_of_nonneg_left h3 hx
    have := mul_le_mul_of_nonneg_left k3 hx0
    simp only; linarith
  · have := mul_le_mul_of_nonneg_left h4 hx
    have := mul_le_mul_of_nonneg_left k4 hx0
    simp only; linarith
  · intro δ u y
    have := mul_le_mul_of_nonneg_left (h6 δ u y) hx
    have := mul_le_mul_of_nonneg_left (k6 δ u y) hx0
    simp only; linarith

/-- `U` is convex in the comparison point. -/
theorem cmp_convex {F : V → ℝ} {G : V → V} (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y) {b : ℝ}
    (hb : 0 ≤ b) (s : V) (E : ℝ) (Z u m y : V) (p : Use) (hp : p.Ok) :
    cmp F b s E Z (m + (p.u • (u - m) + p.y • (y - m)))
      ≤ p.u * cmp F b s E Z u + (1 - p.u - p.y) * cmp F b s E Z m + p.y * cmp F b s E Z y := by
  set w := m + (p.u • (u - m) + p.y • (y - m)) with hw
  have hm : 0 ≤ 1 - p.u - p.y := by linarith [hp.m0]
  have e0 : p.u • (u - w) + (1 - p.u - p.y) • (m - w) + p.y • (y - w) = 0 := by
    rw [hw]; module
  have e1 : p.u * ⟪G w, u - w⟫ + (1 - p.u - p.y) * ⟪G w, m - w⟫ + p.y * ⟪G w, y - w⟫ = 0 := by
    simpa [inner_add_right, inner_smul_right] using congrArg (fun v => ⟪G w, v⟫) e0
  have hconv : F w ≤ p.u * F u + (1 - p.u - p.y) * F m + p.y * F y := by
    have h1 := mul_le_mul_of_nonneg_left (hF w u) hp.u0
    have h2 := mul_le_mul_of_nonneg_left (hF w m) hm
    have h3 := mul_le_mul_of_nonneg_left (hF w y) hp.y0
    linarith
  have aff : ∀ v : V, ‖s - v‖ ^ 2 - ‖Z - v‖ ^ 2 = ‖s‖ ^ 2 - ‖Z‖ ^ 2 - 2 * ⟪s - Z, v⟫ := by
    intro v
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  have e2 : ⟪s - Z, w⟫ = p.u * ⟪s - Z, u⟫ + (1 - p.u - p.y) * ⟪s - Z, m⟫ + p.y * ⟪s - Z, y⟫ := by
    have : w = p.u • u + (1 - p.u - p.y) • m + p.y • y := by rw [hw]; module
    rw [this]; simp only [inner_add_right, inner_smul_right]
  have h4 := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 2 * b)
  have a1 := aff u; have a2 := aff m; have a3 := aff y; have a4 := aff w
  simp only [cmp]
  have : ∀ v, 2 * b * F v + ‖s - v‖ ^ 2 - ‖Z - v‖ ^ 2 - E
      = 2 * b * F v + (‖s‖ ^ 2 - ‖Z‖ ^ 2 - 2 * ⟪s - Z, v⟫) - E := fun v => by linarith [aff v]
  rw [this, this, this, this, e2]
  linarith

/-- One draw of the last call. -/
theorem stop_pointwise {F : V → ℝ} {G : V → V} (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y)
    {b d y l t c lam t' c' M A₀ A B σ ρ : ℝ} (hb : 0 ≤ b) (ht' : 0 ≤ t')
    (hl : l ≤ M * ((1 - d) * b ^ 2)) (p q : Use) (hp : p.Ok) (hq : q.Ok) (hM : p.μ + q.μ = M)
    (hAB : A + B = M - 1)
    (hX : ∀ δ u y : V, σ * ‖y‖ ^ 2 - ρ * ‖u‖ ^ 2 ≤ (A + B) * ‖δ‖ ^ 2 - 2 * (A - A₀) * ⟪δ, u⟫
      + c * ‖δ - y‖ ^ 2 + 2 * lam * A₀ * ⟪δ, y⟫
      - c' * (p.μ * ‖δ - (p.u • u + p.y • y)‖ ^ 2 + q.μ * ‖δ - (q.u • u + q.y • y)‖ ^ 2))
    (s : V) (E : ℝ) (Z u m Y : V) :
    p.μ * lab F G b d t' c' s E Z (m + (p.u • (u - m) + p.y • (Y - m)))
      + q.μ * lab F G b d t' c' s E Z (m + (q.u • (u - m) + q.y • (Y - m)))
      + (A - t' * (p.μ * p.u + q.μ * q.u)) * cmp F b s E Z u
      + (B - t' * (p.μ * (1 - p.u - p.y) + q.μ * (1 - q.u - q.y))) * cmp F b s E Z m
      + (t - t' * (p.μ * p.y + q.μ * q.y)) * cmp F b s E Z Y
      + (2 * (M * b - y) * F Z - A * (2 * b * F u + ‖s - u‖ ^ 2) - B * (2 * b * F m + ‖s - m‖ ^ 2)
        + (A - ρ) * ‖u - m‖ ^ 2 + σ * ‖Y - m‖ ^ 2
        - 2 * A₀ * ⟪Z - m, u - m⟫ - 2 * lam * A₀ * ⟪Z - m, Y - m⟫)
      ≤ E - 2 * y * F Z - l * ‖G Z‖ ^ 2 + t * cmp F b s E Z Y + c * ‖Z - Y‖ ^ 2 := by
  have c1 := mul_le_mul_of_nonneg_left (cmp_convex hF hb s E Z u m Y p hp)
    (mul_nonneg ht' hp.μ0)
  have c2 := mul_le_mul_of_nonneg_left (cmp_convex hF hb s E Z u m Y q hq)
    (mul_nonneg ht' hq.μ0)
  have h := hX (Z - m) (u - m) (Y - m)
  have r1 : ∀ v : V, Z - (m + v) = Z - m - v := fun v => by abel
  have r2 : Z - m - (Y - m) = Z - Y := by abel
  have r3 : ‖Z - u‖ ^ 2 = ‖Z - m‖ ^ 2 - 2 * ⟪Z - m, u - m⟫ + ‖u - m‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  have h3 := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖G Z‖)
  rw [r2] at h
  have eu : A * cmp F b s E Z u = A * (2 * b * F u + ‖s - u‖ ^ 2
      - (‖Z - m‖ ^ 2 - 2 * ⟪Z - m, u - m⟫ + ‖u - m‖ ^ 2) - E) := by rw [cmp, r3]
  have em : B * cmp F b s E Z m = B * (2 * b * F m + ‖s - m‖ ^ 2 - ‖Z - m‖ ^ 2 - E) := rfl
  have hE : E = M * E - (A + B) * E := by rw [hAB]; ring
  simp only [lab, r1]
  subst hM
  nlinarith

/-- **The last call**, averaged over its own draw. -/
theorem stop_bound {F : V → ℝ} {G : V → V} (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y)
    {b d y l t c lam t' c' M A₀ A B σ ρ : ℝ} (hb : 0 ≤ b) (ht' : 0 ≤ t')
    (hl : l ≤ M * ((1 - d) * b ^ 2)) (hs : StopOK V t c lam t' c' M A₀ A B σ ρ)
    {L : WLaw} (h0 : ∀ a ∈ L, 0 ≤ a.1) (h1 : ex L (fun _ => 1) = 1) (s : V) (E : Draw → ℝ)
    (Z : Draw → V) (hv : ∀ y, 0 ≤ ex L fun a => lab F G b d t' c' s (E a) (Z a) y)
    (hu : ∀ y, 0 ≤ ex L fun a => cmp F b s (E a) (Z a) y) (u m Y : V) :
    2 * (M * b - y) * ex L (fun a => F (Z a)) - A * (2 * b * F u + ‖s - u‖ ^ 2)
        - B * (2 * b * F m + ‖s - m‖ ^ 2) + (A - ρ) * ‖u - m‖ ^ 2 + σ * ‖Y - m‖ ^ 2
        - 2 * A₀ * ⟪exv L Z - m, u - m⟫ - 2 * lam * A₀ * ⟪exv L Z - m, Y - m⟫
      ≤ ex L fun a => E a - 2 * y * F (Z a) - l * ‖G (Z a)‖ ^ 2
          + t * cmp F b s (E a) (Z a) Y + c * ‖Z a - Y‖ ^ 2 := by
  obtain ⟨hAB, p, q, hp, hq, hM, hA, hB, ht, hX⟩ := hs
  have h := ex_le h0 fun a =>
    stop_pointwise hF (y := y) (t := t) hb ht' hl p q hp hq hM hAB hX s (E a) (Z a) u m Y
  refine le_trans ?_ h
  have i1 : ∀ v : V, ex L (fun a => ⟪Z a - m, v⟫) = ⟪exv L Z - m, v⟫ := by
    intro v
    simp only [inner_sub_left, ex_sub, ex_inner_left]
    rw [exv_const h1]
  have e : ∀ k : ℝ, ex L (fun _ => k) = k := fun k => by rw [ex_const, h1, mul_one]
  simp only [ex_add, ex_sub, ex_mul, i1, e]
  have a1 := mul_nonneg hp.μ0 (hv (m + (p.u • (u - m) + p.y • (Y - m))))
  have a2 := mul_nonneg hq.μ0 (hv (m + (q.u • (u - m) + q.y • (Y - m))))
  have a3 := mul_nonneg (sub_nonneg.2 hA) (hu u)
  have a4 := mul_nonneg (sub_nonneg.2 hB) (hu m)
  have a5 := mul_nonneg (sub_nonneg.2 ht) (hu Y)
  linarith

/-- **An earlier call** pays for its comparison with its own output and for the variance `κ`. -/
theorem node_bound {F : V → ℝ} {G : V → V} (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y)
    {a d t' c' π γ u κ : ℝ} (ha : 0 ≤ a) (hπ : 0 ≤ π) (hu : 0 ≤ u)
    (hγ : γ ≤ π * ((1 - d) * a ^ 2)) (ht : π * t' ≤ u) (hc : π * c' ≤ 2 * u + κ)
    {L : WLaw} (h0 : ∀ a ∈ L, 0 ≤ a.1) (h1 : ex L (fun _ => 1) = 1) (s : V) (E : Draw → ℝ)
    (Z : Draw → V) (hv : ∀ y, 0 ≤ ex L fun e => lab F G a d t' c' s (E e) (Z e) y)
    (hU : ∀ y, 0 ≤ ex L fun e => cmp F a s (E e) (Z e) y) :
    0 ≤ ex L fun e => π * (E e - 2 * a * F (Z e)) - γ * ‖G (Z e)‖ ^ 2
      + u * (2 * a * F (Z e) + ‖s - Z e‖ ^ 2 - E e) + κ * ‖Z e - exv L Z‖ ^ 2 := by
  set μ := exv L Z with hμ
  have e : ∀ k : ℝ, ex L (fun _ => k) = k := fun k => by rw [ex_const, h1, mul_one]
  have h := ex_le (L := L) h0 fun e => show
      π * lab F G a d t' c' s (E e) (Z e) μ + (u - π * t') * cmp F a s (E e) (Z e) μ
        + u * (2 * a * (F (Z e) - F μ) + (‖Z e - s‖ ^ 2 - ‖s - μ‖ ^ 2) + ‖Z e - μ‖ ^ 2)
        + (κ - π * c') * ‖Z e - μ‖ ^ 2
      ≤ π * (E e - 2 * a * F (Z e)) - γ * ‖G (Z e)‖ ^ 2
        + u * (2 * a * F (Z e) + ‖s - Z e‖ ^ 2 - E e) + κ * ‖Z e - μ‖ ^ 2 from by
    have h3 := mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖G (Z e)‖)
    rw [norm_sub_rev (Z e) s]
    simp only [lab, cmp]
    linarith
  refine le_trans ?_ h
  have d1 := ex_dist L h1 Z s
  rw [← hμ, norm_sub_rev μ s] at d1
  simp only [ex_add, ex_mul, ex_sub, e, d1]
  have a1 := mul_nonneg hπ (hv μ)
  have a2 := mul_nonneg (sub_nonneg.2 ht) (hU μ)
  have a3 := ex_jensen hF L h0 h1 Z
  rw [← hμ] at a3
  have a4 : 0 ≤ ex L fun e => ‖Z e - μ‖ ^ 2 := by
    have := ex_le (L := L) (φ := fun _ => 0) h0 fun e => sq_nonneg ‖Z e - μ‖
    rwa [e] at this
  have a5 := mul_nonneg (mul_nonneg hu ha) (sub_nonneg.2 a3)
  have a6 := mul_nonneg (by linarith : 0 ≤ 2 * u + κ - π * c') a4
  linarith

end Rec
