import LeanCertificates.Lower.Atoms

/-!
# The value of a ramp of rate `v`

`Gv n v s h`: a ramp of rate `v` was started at elapsed time `s` ago; its value on the schedule `h`
is renormalized by `e^(vs)`. Survival costs exactly `e^(-v h)`; a crossing with overshoot time `c`
starts ramps of rates `y/c`.
-/

open Finset

namespace Lower

noncomputable def zeta (η : ℝ) (l : ℕ) : ℝ := η * (l + 1)
noncomputable def Zg (η : ℝ) (L : ℕ) : ℝ := ∑ l ∈ range L, η * (zeta η l ^ 2 / 2 * Real.exp (-zeta η l))

/-- Ratios `y/ζ` where `y` has the finite law `Y` and `ζ` has a discretized Gamma law. -/
noncomputable def ratios (Y : List (ℝ × ℝ)) (η : ℝ) (L : ℕ) : List (ℝ × ℝ) :=
  Y.flatMap fun b => (List.range L).map fun l =>
    (b.1 * (η * (zeta η l ^ 2 / 2 * Real.exp (-zeta η l)) / Zg η L), b.2 / zeta η l)

theorem list_range_sum (L : ℕ) (f : ℕ → ℝ) : ((List.range L).map f).sum = ∑ l ∈ range L, f l := by
  induction L with
  | zero => simp
  | succ L ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem zeta_pos {η : ℝ} (hη : 0 < η) (l : ℕ) : 0 < zeta η l := by unfold zeta; positivity

theorem Zg_pos {η : ℝ} (hη : 0 < η) {L : ℕ} (hL : 0 < L) : 0 < Zg η L :=
  sum_pos (fun l _ => by have := zeta_pos hη l; positivity) ⟨0, by simpa using hL⟩

theorem law_ratios {Y : List (ℝ × ℝ)} (hY : Law Y) {η : ℝ} (hη : 0 < η) {L : ℕ} (hL : 0 < L) :
    Law (ratios Y η L) := by
  have hZ := Zg_pos hη hL
  constructor
  · intro a ha
    simp only [ratios, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨b, hb, l, _, rfl⟩ := ha
    obtain ⟨b1, b2⟩ := hY.pos b hb
    have := zeta_pos hη l
    exact ⟨by positivity, by positivity⟩
  · rw [ratios, sum_flatMap, ← hY.one]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    rw [List.map_map, list_range_sum]
    simp only [Function.comp]
    rw [← mul_sum, ← Finset.sum_div]
    change b.1 * (Zg η L / Zg η L) = b.1
    rw [div_self hZ.ne', mul_one]

section
variable (Y : List (ℝ × ℝ)) (η : ℝ) (L : ℕ) (δ : ℝ)

noncomputable def Gv (n : ℕ) (v s : ℝ) (h : List ℝ) : ℝ :=
  ∑ l ∈ range L, if s + δ ≤ zeta η l / v then
    η * (v ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) * Qv (ratios Y η L) δ n (zeta η l / v - s) h else 0

variable {Y η L δ}

theorem Gv_nonneg (hY : Law Y) (hη : 0 < η) (hL : 0 < L) (hδ : 0 ≤ δ) (n : ℕ) {v s : ℝ} {h : List ℝ}
    (h0 : ∀ t ∈ h, 0 ≤ t) : 0 ≤ Gv Y η L δ n v s h := by
  refine sum_nonneg fun l _ => ?_
  split_ifs with h1
  · exact mul_nonneg (by positivity) (Qv_nonneg (law_ratios hY hη hL) hδ h n _ (by linarith) h0)
  · exact le_rfl

theorem Gv_mono (hY : Law Y) (hη : 0 < η) (hL : 0 < L) (hδ : 0 ≤ δ) (n : ℕ) {v s : ℝ} {h : List ℝ}
    (h0 : ∀ t ∈ h, 0 ≤ t) : Gv Y η L δ n v s h ≤ Gv Y η L δ (n + 1) v s h := by
  refine sum_le_sum fun l _ => ?_
  split_ifs with h1
  · exact mul_le_mul_of_nonneg_left (Qv_mono (law_ratios hY hη hL) hδ h n _ (by linarith) h0)
      (by positivity)
  · exact le_rfl

/-- A crossing with overshoot time `c` starts ramps of rates `y/c`. -/
theorem crossing (hY : Law Y) (hη : 0 < η) (hL : 0 < L) (hδ : 0 ≤ δ) (n : ℕ) {c : ℝ} (hc : 0 < c)
    {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t) :
    c ^ 2 / Zg η L * (Y.map fun b => b.1 * Gv Y η L δ n (b.2 / c) 0 h).sum
      ≤ ((ratios Y η L).map fun a => a.1 * (a.2 ^ 2 * Qv (ratios Y η L) δ n (c / a.2) h)).sum := by
  have hZ := Zg_pos hη hL
  rw [ratios, sum_flatMap, ← List.sum_map_mul_left]
  refine sum_map_le _ fun b hb => ?_
  obtain ⟨b1, b2⟩ := hY.pos b hb
  rw [List.map_map, list_range_sum, Gv, mul_sum, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hz := zeta_pos hη l
  simp only [Function.comp]
  have e : c / (b.2 / zeta η l) = zeta η l / (b.2 / c) - 0 := by field_simp; ring
  rw [← ratios, e]
  have hq := Qv_nonneg (law_ratios hY hη hL) hδ h n (zeta η l / (b.2 / c) - 0)
    (by rw [sub_zero]; positivity) h0
  split_ifs with h1
  · apply le_of_eq
    rw [mul_zero, sub_zero (zeta η l)]
    field_simp
  · rw [mul_zero, mul_zero]; positivity

/-- A step: survival, and crossings with overshoot time `c = h₀ + s - ζ/v ≥ δ`. -/
theorem Gv_step (hY : Law Y) (hη : 0 < η) (hL : 0 < L) (hδ : 0 < δ) (n : ℕ) {v s h₀ : ℝ} (hv : 0 < v)
    {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t) (hh : 0 ≤ h₀) :
    Real.exp (-(v * h₀)) * Gv Y η L δ (n + 1) v (s + h₀) h
      + ∑ l ∈ range L, (if s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h₀ then
          η * (v ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) * ((h₀ - (zeta η l / v - s)) ^ 2 / Zg η L
            * (Y.map fun b => b.1 * Gv Y η L δ n (b.2 / (h₀ - (zeta η l / v - s))) 0 h).sum) else 0)
      ≤ Gv Y η L δ (n + 1) v s (h₀ :: h) := by
  rw [Gv, Gv, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  by_cases h1 : s + h₀ + δ ≤ zeta η l / v
  · have h2 : s + δ ≤ zeta η l / v := by linarith
    have h3 : ¬ (s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h₀) := fun h => by linarith [h.2]
    have h4 : h₀ + δ ≤ zeta η l / v - s := by linarith
    rw [ite_eq_right h3, ite_eq_left h1, ite_eq_left h2, add_zero]
    have e : Real.exp (-(zeta η l - v * s))
        = Real.exp (-(v * h₀)) * Real.exp (-(zeta η l - v * (s + h₀))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Qv (ratios Y η L) δ (n + 1) (zeta η l / v - s) (h₀ :: h)
        = Qv (ratios Y η L) δ (n + 1) (zeta η l / v - (s + h₀)) h := by
      simp only [Qv, h4, ite_true]; congr 1; ring
    rw [e, e2]; apply le_of_eq; ring
  · rw [ite_eq_right h1, mul_zero, zero_add]
    by_cases h2 : s + δ ≤ zeta η l / v
    · by_cases h3 : zeta η l / v - s + δ ≤ h₀
      · have h4 : ¬ h₀ + δ ≤ zeta η l / v - s := fun h => by linarith
        rw [ite_eq_left ⟨h2, h3⟩, ite_eq_left h2]
        have e2 : Qv (ratios Y η L) δ (n + 1) (zeta η l / v - s) (h₀ :: h)
            = ((ratios Y η L).map fun a => a.1 * (a.2 ^ 2
              * Qv (ratios Y η L) δ n ((h₀ - (zeta η l / v - s)) / a.2) h)).sum := by
          simp only [Qv, h4, h3, ite_true, ite_false]
        rw [e2]
        exact mul_le_mul_of_nonneg_left (crossing hY hη hL hδ.le n (by linarith) h0) (by positivity)
      · rw [ite_eq_right (fun h => h3 h.2), ite_eq_left h2]
        refine mul_nonneg (by positivity) (Qv_nonneg (law_ratios hY hη hL) hδ.le _ _ _ (by linarith) ?_)
        simpa using ⟨hh, h0⟩
    · rw [ite_eq_right (fun h => h2 h.1), ite_eq_right h2]

end
end Lower
