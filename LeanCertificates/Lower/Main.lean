import LeanCertificates.Lower.Realize
import LeanCertificates.Lower.Prefix
import LeanCertificates.Lower.Constants

/-!
# The lower bound with threshold `100000/66783 = 1.497387…`, conditional on the timer law

The convex realization is proved (`Realize.lean`), so the ramp lemma follows from `TimerLaw β`
(`Local.lean`). That hypothesis is the only thing not proved: it contains the restart law, the
seven-bit estimate, the restriction to a finite window and the telescoping.
-/

namespace Lower

theorem lower_bound_of_ramp
    (ramp : ∀ β : ℝ, 1 / 2 < β → β < 66783 / 100000 → RampLemma β)
    (q : ℝ) (hq : 100000 / 66783 < q) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x xs : EuclideanSpace ℝ (Fin d)), SmoothConvex f xs ∧ ‖x - xs‖ ≤ 1 ∧
        ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) →
          (T : ℝ) ^ (-q) ≤ f (GD.run (gradient f) x h) - f xs := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have h1 : 1 / q < 66783 / 100000 := by rw [div_lt_iff₀ hq0]; linarith
  obtain ⟨β, h2, h3⟩ := exists_between (max_lt h1 (by norm_num : (1 / 2 : ℝ) < 66783 / 100000))
  have hβ := (le_max_right _ _).trans_lt h2
  refine hard_of_ramp hβ (by linarith) (ramp β hβ h3) ?_
  rw [div_lt_comm₀ (by linarith) hq0]
  exact (le_max_left _ _).trans_lt h2

/-- The analytic milestone: exponents above `3/2` need the ramp lemma only below `2/3`. -/
theorem three_halves_of_ramp (ramp : ∀ β : ℝ, 1 / 2 < β → β < 2 / 3 → RampLemma β)
    (q : ℝ) (hq : 3 / 2 < q) : ∃ T₀ : ℕ, ∀ T ≥ T₀, HardInstance T ((T : ℝ) ^ (-q)) := by
  have hq0 : 0 < q := by linarith
  have h1 : 1 / q < 2 / 3 := by rw [div_lt_iff₀ hq0]; linarith
  obtain ⟨β, h2, h3⟩ := exists_between (max_lt h1 (by norm_num : (1 / 2 : ℝ) < 2 / 3))
  have hβ := (le_max_right _ _).trans_lt h2
  refine hard_of_ramp hβ (by linarith) (ramp β hβ h3) ?_
  rw [div_lt_comm₀ (by linarith) hq0]
  exact (le_max_left _ _).trans_lt h2

theorem lower_bound_of_timerLaw
    (timer : ∀ β : ℝ, 1 / 2 < β → β < 66783 / 100000 → TimerLaw β)
    (q : ℝ) (hq : 100000 / 66783 < q) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x xs : EuclideanSpace ℝ (Fin d)), SmoothConvex f xs ∧ ‖x - xs‖ ≤ 1 ∧
        ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) →
          (T : ℝ) ^ (-q) ≤ f (GD.run (gradient f) x h) - f xs :=
  lower_bound_of_ramp (fun β h1 h2 => ramp_of_timerLaw (by linarith) (by linarith) (timer β h1 h2)) q hq

theorem three_halves_of_timerLaw (timer : ∀ β : ℝ, 1 / 2 < β → β < 2 / 3 → TimerLaw β)
    (q : ℝ) (hq : 3 / 2 < q) : ∃ T₀ : ℕ, ∀ T ≥ T₀, HardInstance T ((T : ℝ) ^ (-q)) :=
  three_halves_of_ramp (fun β h1 h2 => ramp_of_timerLaw (by linarith) (by linarith) (timer β h1 h2)) q hq

end Lower

#print axioms Lower.lower_bound_of_ramp
#print axioms Lower.three_halves_of_ramp
#print axioms Lower.exists_prefix
#print axioms Lower.neg_I_lt
#print axioms Lower.restart_derivative
#print axioms Lower.lower_bound_of_timerLaw
#print axioms Lower.three_halves_of_timerLaw
#print axioms Lower.realize
