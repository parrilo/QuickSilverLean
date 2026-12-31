import Mathlib

/-!
# Gradient descent, the energy of a schedule, and the telescoping inequality

A schedule is a list of nonnegative stepsizes `h`. Gradient descent runs
`x ↦ x - h • ∇f x` along the list.
-/

open scoped RealInnerProductSpace Gradient

namespace GD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Last iterate of `x ↦ x - h • g x` along the schedule. -/
def run (g : E → E) : E → List ℝ → E
  | x, [] => x
  | x, h :: hs => run g (x - h • g x) hs

/-- `∑ (2 hₜ f(xₜ) - hₜ² ‖g(xₜ)‖²)` along the schedule. -/
def energy (f : E → ℝ) (g : E → E) : E → List ℝ → ℝ
  | _, [] => 0
  | x, h :: hs => 2 * h * f x - h ^ 2 * ‖g x‖ ^ 2 + energy f g (x - h • g x) hs

theorem run_append (g : E → E) (x : E) (a b : List ℝ) :
    run g x (a ++ b) = run g (run g x a) b := by
  induction a generalizing x with
  | nil => rfl
  | cons h a ih => simp [run, ih]

theorem run_replicate_zero (g : E → E) (x : E) (n : ℕ) :
    run g x (List.replicate n 0) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, run, ih]

/-- Telescoping: `U(y) = 2 S f(y) - E + ‖u - y‖² - ‖z - y‖² ≥ 0` whenever `g` gives
supporting hyperplanes at every point. -/
theorem upper_nonneg (f : E → ℝ) (g : E → E)
    (hg : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (y : E) (hs : List ℝ)
    (h0 : ∀ h ∈ hs, 0 ≤ h) (x : E) :
    0 ≤ 2 * hs.sum * f y - energy f g x hs + ‖x - y‖ ^ 2 - ‖run g x hs - y‖ ^ 2 := by
  induction hs generalizing x with
  | nil => simp [energy, run]
  | cons h hs ih =>
    have h1 : 0 ≤ h := h0 h (by simp)
    have h2 := ih (fun k hk => h0 k (by simp [hk])) (x - h • g x)
    have h3 := mul_le_mul_of_nonneg_left (hg x y) h1
    have e1 : ‖x - h • g x - y‖ ^ 2
        = ‖x - y‖ ^ 2 + 2 * h * ⟪g x, y - x⟫ + h ^ 2 * ‖g x‖ ^ 2 := by
      have : x - h • g x - y = (x - y) - h • g x := by abel
      rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_comm, ← neg_sub y x, inner_neg_right]
      ring
    simp only [energy, run, List.sum_cons]
    rw [e1] at h2
    nlinarith

end GD

/-- The problem class: convex and differentiable with 1-Lipschitz gradient, minimized at `xs`. -/
structure SmoothConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (xs : E) : Prop where
  convex : ConvexOn ℝ Set.univ f
  diff : Differentiable ℝ f
  lip : LipschitzWith 1 (∇ f)
  isMin : ∀ x, f xs ≤ f x

namespace SmoothConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {xs : E}

/-- Supporting hyperplane inequality. -/
theorem support (H : SmoothConvex f xs) (x y : E) : f x + ⟪∇ f x, y - x⟫ ≤ f y := by
  -- restrict to the segment from `x` to `y`
  let φ : ℝ → ℝ := fun t => f (AffineMap.lineMap x y t)
  have hφ : ConvexOn ℝ Set.univ φ := by
    have := H.convex.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    rw [Set.preimage_univ] at this
    exact this
  have hd : HasDerivAt φ ⟪∇ f x, y - x⟫ 0 := by
    have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f x))
        (AffineMap.lineMap x y (0 : ℝ)) := by
      simpa using (H.diff x).hasGradientAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (AffineMap.lineMap x y t : E)) (y - x) 0 :=
      AffineMap.hasDerivAt_lineMap
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  have h := hφ.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos hd
  simp only [slope, φ, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero,
    sub_zero, inv_one, vsub_eq_sub, one_smul] at h
  linarith

theorem grad_min (H : SmoothConvex f xs) : ∇ f xs = 0 := by
  have h : IsLocalMin f xs := Filter.Eventually.of_forall H.isMin
  simp [gradient, h.fderiv_eq_zero]

/-- The crude bound before any step is taken. -/
theorem gap_le (H : SmoothConvex f xs) (x : E) : f x - f xs ≤ ‖x - xs‖ ^ 2 := by
  have h1 := H.support x xs
  have h2 : ‖∇ f x‖ ≤ ‖x - xs‖ := by
    have := H.lip.dist_le_mul x xs
    simpa [dist_eq_norm, H.grad_min] using this
  have h3 := real_inner_le_norm (∇ f x) (x - xs)
  have h4 : ⟪∇ f x, xs - x⟫ = -⟪∇ f x, x - xs⟫ := by rw [← inner_neg_right, neg_sub]
  nlinarith [norm_nonneg (x - xs), norm_nonneg (∇ f x)]

end SmoothConvex
