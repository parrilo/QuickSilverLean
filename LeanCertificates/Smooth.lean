import LeanCertificates.GD

/-!
# Smooth interpolation, one gradient step and the binary join

`PrimAt f x S l` is the primitive `E - 2 S f(z) - S² ‖∇f(z)‖² ≥ 0` for one schedule and start.
One step of length at most one has it, and two schedules can be joined by a bridge.
-/

open scoped RealInnerProductSpace Gradient

namespace SmoothConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {xs : E}

theorem descent (H : SmoothConvex f xs) (x d : E) :
    f (x + d) ≤ f x + ⟪∇ f x, d⟫ + ‖d‖ ^ 2 / 2 := by
  let ψ : ℝ → ℝ := fun t => f (x + t • d) - t * ⟪∇ f x, d⟫ - t ^ 2 / 2 * ‖d‖ ^ 2
  have hd : ∀ t, HasDerivAt ψ (⟪∇ f (x + t • d), d⟫ - ⟪∇ f x, d⟫ - t * ‖d‖ ^ 2) t := by
    intro t
    have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f (x + t • d))) (x + t • d) :=
      (H.diff _).hasGradientAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h3' : HasDerivAt (f ∘ fun t : ℝ => x + t • d)
        (InnerProductSpace.toDual ℝ E (∇ f (x + t • d)) d) t :=
      HasFDerivAt.comp_hasDerivAt t h1 h2
    have h3 : HasDerivAt (fun t : ℝ => f (x + t • d)) ⟪∇ f (x + t • d), d⟫ t := h3'
    have h4 : HasDerivAt (fun t : ℝ => t * ⟪∇ f x, d⟫) ⟪∇ f x, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, d⟫
    have h5 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * ‖d‖ ^ 2) (t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const (‖d‖ ^ 2)
      convert this using 1
      norm_num
    exact (h3.sub h4).sub h5
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have h1 : ‖∇ f (x + t • d) - ∇ f x‖ ≤ t * ‖d‖ := by
      have := H.lip.dist_le_mul (x + t • d) x
      simpa [dist_eq_norm, norm_smul, abs_of_pos ht.1] using this
    have h2 := real_inner_le_norm (∇ f (x + t • d) - ∇ f x) d
    rw [inner_sub_left] at h2
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg d)]
  have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, one_smul, zero_smul, add_zero] at h
  linarith

/-- The interpolation inequality for convex functions with 1-Lipschitz gradient. -/
theorem interp (H : SmoothConvex f xs) (u z : E) :
    f z + ⟪∇ f z, u - z⟫ + ‖∇ f u - ∇ f z‖ ^ 2 / 2 ≤ f u := by
  set d := ∇ f u - ∇ f z with hd
  have h1 := H.descent u (-d)
  have h2 := H.support z (u + -d)
  have e1 : ⟪∇ f u, -d⟫ = -⟪∇ f u, d⟫ := inner_neg_right _ _
  have e2 : ⟪∇ f z, u + -d - z⟫ = ⟪∇ f z, u - z⟫ - ⟪∇ f z, d⟫ := by
    rw [show u + -d - z = (u - z) - d by abel, inner_sub_right]
  have e3 : ⟪∇ f u, d⟫ - ⟪∇ f z, d⟫ = ‖d‖ ^ 2 := by
    rw [← inner_sub_left, ← hd, real_inner_self_eq_norm_sq]
  rw [norm_neg] at h1
  linarith

end SmoothConvex

namespace GD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem energy_append (f : E → ℝ) (g : E → E) (x : E) (a b : List ℝ) :
    energy f g x (a ++ b) = energy f g x a + energy f g (run g x a) b := by
  induction a generalizing x with
  | nil => simp [energy, run]
  | cons h a ih => simp [energy, run, ih]; ring

/-- The primitive of one schedule of mass `S` from one start. -/
def prim (f : E → ℝ) (g : E → E) (x : E) (S : ℝ) (l : List ℝ) : ℝ :=
  energy f g x l - 2 * S * f (run g x l) - S ^ 2 * ‖g (run g x l)‖ ^ 2

variable [CompleteSpace E] {f : E → ℝ} {xs : E}

theorem prim_step (H : SmoothConvex f xs) (x : E) {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    0 ≤ prim f (∇ f) x S [S] := by
  have h := H.interp x (x - S • ∇ f x)
  set z := x - S • ∇ f x with hz
  have e1 : ⟪∇ f z, x - z⟫ = S * ⟪∇ f z, ∇ f x⟫ := by
    rw [hz, sub_sub_cancel, inner_smul_right]
  have e2 := norm_sub_sq_real (∇ f x) (∇ f z)
  rw [real_inner_comm] at e2
  rw [e1] at h
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * S)
  have h3 : 0 ≤ S * (1 - S) * ‖∇ f x - ∇ f z‖ ^ 2 :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
  simp only [prim, energy, run, ← hz]
  nlinarith

/-- The binary join. `a, b` are relative masses, `H` the bridge. -/
theorem prim_join (Hf : SmoothConvex f xs) (x : E) {S a b h : ℝ} (hS : 0 < S) (ha : 0 < a)
    (hb : 0 < b) (hh : 0 ≤ h) (hab : a + h + b = 1) (hle : h ≤ a * b) (l₁ l₂ : List ℝ)
    (n₂ : ∀ t ∈ l₂, 0 ≤ t) (m₂ : l₂.sum = S * b)
    (p₁ : 0 ≤ prim f (∇ f) x (S * a) l₁)
    (p₂ : 0 ≤ prim f (∇ f) (run (∇ f) x l₁ - (S * h) • ∇ f (run (∇ f) x l₁)) (S * b) l₂) :
    0 ≤ prim f (∇ f) x S (l₁ ++ (S * h) :: l₂) := by
  set z := run (∇ f) x l₁ with hz
  set u := z - (S * h) • ∇ f z with hu
  set t := run (∇ f) u l₂ with ht
  have hx : 0 < 1 - a := by linarith
  have hb1 : b < 1 := by linarith
  -- multipliers
  set A := (1 / b - 1) / (1 - a) with hA
  set V := 1 / b ^ 2 - 1 - A with hV
  set D := a ^ 2 - h ^ 2 / b ^ 2 with hD
  set C := h * V + D / (1 - a) with hC
  have hA0 : 0 ≤ A := div_nonneg (by rw [sub_nonneg, le_div_iff₀ hb]; linarith) hx.le
  have hV0 : 0 ≤ V := by
    have : V = (1 - b) * (1 - a - a * b) / (b ^ 2 * (1 - a)) := by
      rw [hV, hA]; field_simp; ring
    rw [this]
    refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity)
    nlinarith
  have hD0 : 0 ≤ D := by
    have : D = (a * b - h) * (a * b + h) / b ^ 2 := by rw [hD]; field_simp; ring
    rw [this]
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg hh hV0) (div_nonneg hD0 hx.le)
  -- valid inequalities
  have u1 := upper_nonneg f (∇ f) Hf.support z l₂ n₂ u
  have u2 := upper_nonneg f (∇ f) Hf.support t l₂ n₂ u
  have c1 := Hf.support z t
  rw [m₂, ← ht] at u1 u2
  rw [sub_self, norm_zero] at u2
  -- everything in terms of `z - t` and the gradient at `z`
  set p := z - t with hp
  set g := ∇ f z with hg
  have n1 : ‖u - z‖ ^ 2 = (S * h) ^ 2 * ‖g‖ ^ 2 := by
    rw [hu, show z - (S * h) • g - z = -((S * h) • g) by abel, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have n2 : ‖u - t‖ ^ 2 = ‖p‖ ^ 2 - 2 * (S * h) * ⟪g, p⟫ + (S * h) ^ 2 * ‖g‖ ^ 2 := by
    rw [hu, show z - (S * h) • g - t = p - (S * h) • g by rw [hp]; abel, norm_sub_sq_real,
      inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
    ring
  have n3 : ‖t - z‖ ^ 2 = ‖p‖ ^ 2 := by rw [hp, norm_sub_rev]
  have n4 : ⟪g, t - z⟫ = -⟪g, p⟫ := by rw [hp, ← inner_neg_right, neg_sub]
  have sq : ‖(S * (1 - a)) • g - p‖ ^ 2
      = (S * (1 - a)) ^ 2 * ‖g‖ ^ 2 - 2 * (S * (1 - a)) * ⟪g, p⟫ + ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  rw [n1, n3] at u1
  rw [n2] at u2
  rw [n4] at c1
  simp only [prim] at p₁ p₂ ⊢
  rw [energy_append, run_append]
  simp only [energy, run]
  rw [← hz, ← hg, ← hu, ← ht] at *
  have q1 := mul_nonneg hA0 u1
  have q2 := mul_nonneg hV0 u2
  have q3 := mul_nonneg (mul_nonneg hS.le hC0) (sub_nonneg.2 c1)
  have q4 := mul_nonneg (div_nonneg hD0 (sq_nonneg (1 - a)))
    (sq_nonneg ‖(S * (1 - a)) • g - p‖)
  rw [sq] at q4
  have q5 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / b ^ 2) p₂
  have hh' : h = 1 - a - b := by linarith
  have key : energy f (∇ f) x l₁ + (2 * (S * h) * f z - (S * h) ^ 2 * ‖g‖ ^ 2
        + energy f (∇ f) u l₂) - 2 * S * f t - S ^ 2 * ‖∇ f t‖ ^ 2
      = (energy f (∇ f) x l₁ - 2 * (S * a) * f z - (S * a) ^ 2 * ‖g‖ ^ 2)
        + 1 / b ^ 2 * (energy f (∇ f) u l₂ - 2 * (S * b) * f t - (S * b) ^ 2 * ‖∇ f t‖ ^ 2)
        + A * (2 * (S * b) * f z - energy f (∇ f) u l₂ + (S * h) ^ 2 * ‖g‖ ^ 2 - ‖p‖ ^ 2)
        + V * (2 * (S * b) * f t - energy f (∇ f) u l₂
            + (‖p‖ ^ 2 - 2 * (S * h) * ⟪g, p⟫ + (S * h) ^ 2 * ‖g‖ ^ 2) - 0 ^ 2)
        + 2 * (S * C * (f t - (f z + -⟪g, p⟫)))
        + D / (1 - a) ^ 2 * ((S * (1 - a)) ^ 2 * ‖g‖ ^ 2 - 2 * (S * (1 - a)) * ⟪g, p⟫
            + ‖p‖ ^ 2) := by
    rw [hC, hV, hD, hA, hh']
    field_simp
    ring
  rw [key]
  linarith

end GD
