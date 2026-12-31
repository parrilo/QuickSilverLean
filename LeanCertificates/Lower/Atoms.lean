import LeanCertificates.Lower.Chains

/-!
# Timers with finitely many atoms

A ramp of rate `v` has the times `ζ/v`, `ζ = η, 2η, …, Lη`, with the weights of an exponential
clock. Restart ratios are `y/ζ`. After a crossing the new ramp has exactly the same form, with the
new rate `y/c`. All integrals are explicit, so the only analysis is one Riemann sum lemma.
-/

open Finset

namespace Lower

/-- Riemann sums on a shifted grid. -/
theorem riemann {f F : ℝ → ℝ} {Λ C K η c : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ z, 0 ≤ z → z ≤ Λ → |f z| ≤ C)
    (hF : ∀ z z', 0 ≤ z → z ≤ z' → z' ≤ Λ → |F z' - F z - (z' - z) * f z'| ≤ K * (z' - z) ^ 2)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ Λ) (L : ℕ) (hL : B ≤ η * L - c) :
    |∑ l ∈ range L, (if A < η * (l + 1) - c ∧ η * (l + 1) - c ≤ B then η * f (η * (l + 1) - c) else 0)
      - (F B - F A)| ≤ η * (K * (B - A) + 2 * C) := by
  have key : ∀ L : ℕ,
      |∑ l ∈ range L, (if A < η * (l + 1) - c ∧ η * (l + 1) - c ≤ B then η * f (η * (l + 1) - c) else 0)
        - (F (max A (min B (η * L - c))) - F A)| ≤ η * (K * (max A (min B (η * L - c)) - A)
          + (if A < η * L - c then C else 0) + (if B < η * L - c then C else 0)) := by
    intro L
    induction L with
    | zero =>
      have h1 : ¬ A < η * (0 : ℕ) - c := by push_cast; linarith
      have h2 : ¬ B < η * (0 : ℕ) - c := by push_cast; linarith
      have h3 : max A (min B (η * (0 : ℕ) - c)) = A :=
        max_eq_left ((min_le_right _ _).trans (by push_cast; linarith))
      rw [h3]; simp only [h1, h2, ite_false]; simp
    | succ L ih =>
      rw [sum_range_succ]
      push_cast
      set z := η * (L : ℝ) - c with hz
      have hz' : η * ((L : ℝ) + 1) - c = z + η := by rw [hz]; ring
      rw [hz']
      set S := ∑ l ∈ range L,
        (if A < η * (l + 1) - c ∧ η * (l + 1) - c ≤ B then η * f (η * (l + 1) - c) else 0)
      have hKη : 0 ≤ η * K := by positivity
      have hCη : 0 ≤ η * C := by positivity
      rcases le_or_gt (z + η) A with h1 | h1
      · have a1 : max A (min B (z + η)) = A := max_eq_left ((min_le_right _ _).trans h1)
        have a2 : max A (min B z) = A := max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [a2] at ih; rw [a1]
        simp only [not_lt.2 h1, not_lt.2 (by linarith : z ≤ A), not_lt.2 (by linarith : z ≤ B),
          not_lt.2 (by linarith : z + η ≤ B), false_and, ite_false, add_zero] at ih ⊢
        exact ih
      rcases le_or_gt (z + η) B with h2 | h2
      · have a1 : max A (min B (z + η)) = z + η := by rw [min_eq_right h2, max_eq_right h1.le]
        have b1 : ¬ B < z := by linarith
        have b2 : ¬ B < z + η := by linarith
        rw [a1]
        simp only [h1, h2, b1, b2, and_self, ite_true, ite_false, add_zero] at ih ⊢
        rcases le_or_gt z A with h3 | h3
        · have a2 : max A (min B z) = A := max_eq_left ((min_le_right _ _).trans h3)
          rw [a2] at ih
          simp only [not_lt.2 h3, ite_false, sub_self, mul_zero, add_zero, sub_zero] at ih
          have h4 := hF A (z + η) hA h1.le (by linarith)
          have h5 := hC (z + η) (by linarith) (by linarith)
          have e : S + η * f (z + η) - (F (z + η) - F A)
              = S - (F (z + η) - F A - (z + η - A) * f (z + η)) + (A - z) * f (z + η) := by ring
          rw [e]
          have h6 : |(A - z) * f (z + η)| ≤ η * C := by
            rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr; linarith
          have h7 : K * (z + η - A) ^ 2 ≤ η * (K * (z + η - A)) := by
            have : z + η - A ≤ η := by linarith
            have h0 : 0 ≤ K * (z + η - A) := mul_nonneg hK0 (by linarith)
            nlinarith
          have h8 := abs_add_le (S - (F (z + η) - F A - (z + η - A) * f (z + η))) ((A - z) * f (z + η))
          have h9 := abs_sub S (F (z + η) - F A - (z + η - A) * f (z + η))
          linarith
        · have a2 : max A (min B z) = z := by rw [min_eq_right (by linarith), max_eq_right h3.le]
          rw [a2] at ih
          simp only [h3, ite_true] at ih
          have h4 := hF z (z + η) (by linarith) (by linarith) (by linarith)
          rw [add_sub_cancel_left] at h4
          have e : S + η * f (z + η) - (F (z + η) - F A)
              = (S - (F z - F A)) - (F (z + η) - F z - η * f (z + η)) := by ring
          rw [e]
          have h9 := abs_sub (S - (F z - F A)) (F (z + η) - F z - η * f (z + η))
          have : η * (K * (z + η - A) + C) = η * (K * (z - A) + C) + K * η ^ 2 := by ring
          linarith
      · have a1 : max A (min B (z + η)) = B := by rw [min_eq_left h2.le, max_eq_right hAB]
        rw [a1]
        have h3 : ¬ (A < z + η ∧ z + η ≤ B) := fun h => absurd h.2 (not_le.2 h2)
        rw [ite_eq_right h3, add_zero]
        simp only [h1, h2, ite_true]
        rcases lt_or_ge B z with h4 | h4
        · have a2 : max A (min B z) = B := by rw [min_eq_left h4.le, max_eq_right hAB]
          rw [a2] at ih
          simp only [h4, hAB.trans_lt h4, ite_true] at ih
          exact ih
        · set g := max A (min B z) with hg
          have g1 : A ≤ g := le_max_left _ _
          have g2 : g ≤ B := max_le hAB (min_le_left _ _)
          have g3 : B - g ≤ η := by
            have : z ≤ g := by rw [hg, min_eq_right h4]; exact le_max_right _ _
            linarith
          have h5 := hF g B (by linarith) g2 hB
          have h6 := hC B (by linarith) hB
          have e : S - (F B - F A) = (S - (F g - F A)) - (F B - F g - (B - g) * f B)
              - (B - g) * f B := by ring
          rw [e]
          have h7 : |(B - g) * f B| ≤ η * C := by
            rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr
          have h8 : K * (B - g) ^ 2 ≤ η * (K * (B - g)) := by
            have h0 : 0 ≤ K * (B - g) := mul_nonneg hK0 (by linarith)
            nlinarith
          have h9 := abs_sub ((S - (F g - F A)) - (F B - F g - (B - g) * f B)) ((B - g) * f B)
          have h10 := abs_sub (S - (F g - F A)) (F B - F g - (B - g) * f B)
          have h11 : (if A < z then C else 0) ≤ C := by split_ifs <;> linarith
          have h12 := mul_le_mul_of_nonneg_left h11 hη.le
          simp only [not_lt.2 h4, ite_false, add_zero] at ih
          have : η * (K * (g - A) + if A < z then C else 0)
              = η * (K * (g - A)) + η * (if A < z then C else 0) := by ring
          rw [this] at ih
          nlinarith
  have h := key L
  have e : max A (min B (η * L - c)) = B := by rw [min_eq_left hL, max_eq_right hAB]
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
  have h1 : (if A < η * L - c then C else 0) ≤ C := by split_ifs <;> linarith
  have h2 : (if B < η * L - c then C else 0) ≤ C := by split_ifs <;> linarith
  linarith

/-- Quadratic times `e^(-z)` and its antiderivative. -/
noncomputable def qe (a b c z : ℝ) : ℝ := (a + b * z + c * z ^ 2) * Real.exp (-z)
noncomputable def qE (a b c z : ℝ) : ℝ := -((a + b + 2 * c) + (b + 2 * c) * z + c * z ^ 2) * Real.exp (-z)

theorem riemann_qe {a b c D Λ : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ D) (hΛ : 1 ≤ Λ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ Λ) (L : ℕ)
    (hL : B ≤ η * L - s) :
    |∑ l ∈ range L, (if A < η * (l + 1) - s ∧ η * (l + 1) - s ≤ B then
        η * qe a b c (η * (l + 1) - s) else 0) - (qE a b c B - qE a b c A)| ≤ η * (18 * D * Λ ^ 3) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans ha
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hΛ3 : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith [sq_nonneg Λ]
  have bnd : ∀ z, 0 ≤ z → z ≤ Λ → |a + b * z + c * z ^ 2| ≤ 3 * D * Λ ^ 2 := by
    intro z h1 h2
    have h3 : |b * z| ≤ D * Λ ^ 2 := by
      rw [abs_mul, abs_of_nonneg h1]; gcongr; linarith
    have h4 : |c * z ^ 2| ≤ D * Λ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg z)]; gcongr
    have h5 : |a| ≤ D * Λ ^ 2 := ha.trans (le_mul_of_one_le_right hD (by linarith))
    have h6 := abs_add_le (a + b * z) (c * z ^ 2)
    have h7 := abs_add_le a (b * z)
    linarith
  have bnd' : ∀ z, 0 ≤ z → z ≤ Λ → |b + 2 * c * z| ≤ 3 * D * Λ ^ 2 := by
    intro z h1 h2
    have h3 : |b| ≤ D * Λ ^ 2 := hb.trans (le_mul_of_one_le_right hD (by linarith))
    have h4 : |2 * c * z| ≤ 2 * (D * Λ ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
      gcongr; linarith
    have h6 := abs_add_le b (2 * c * z)
    linarith
  have he : ∀ z, 0 ≤ z → Real.exp (-z) ≤ 1 := fun z hz => Real.exp_le_one_iff.2 (by linarith)
  have dE : ∀ z, HasDerivAt (qE a b c) (qe a b c z) z := by
    intro z
    have h1 : HasDerivAt (fun z => -((a + b + 2 * c) + (b + 2 * c) * z + c * z ^ 2))
        (-((b + 2 * c) * 1 + c * (2 * z ^ (2 - 1) * 1))) z :=
      ((((hasDerivAt_id z).const_mul (b + 2 * c)).const_add (a + b + 2 * c)).add
        (((hasDerivAt_id z).pow 2).const_mul c)).neg
    have h2 : HasDerivAt (fun z => Real.exp (-z)) (Real.exp (-z) * -1) z :=
      (hasDerivAt_id z).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    unfold qe; ring
  have de : ∀ z, HasDerivAt (qe a b c) ((b + 2 * c * z) * Real.exp (-z) - qe a b c z) z := by
    intro z
    have h1 : HasDerivAt (fun z => a + b * z + c * z ^ 2) (b * 1 + c * (2 * z ^ (2 - 1) * 1)) z :=
      (((hasDerivAt_id z).const_mul b).const_add a).add (((hasDerivAt_id z).pow 2).const_mul c)
    have h2 : HasDerivAt (fun z => Real.exp (-z)) (Real.exp (-z) * -1) z :=
      (hasDerivAt_id z).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    unfold qe; ring
  have hC : ∀ z, 0 ≤ z → z ≤ Λ → |qe a b c z| ≤ 3 * D * Λ ^ 2 := by
    intro z h1 h2
    unfold qe
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (3 * D * Λ ^ 2) * 1 := by gcongr; exacts [bnd z h1 h2, he z h1]
      _ = _ := mul_one _
  have hlip : ∀ z z', 0 ≤ z → z ≤ z' → z' ≤ Λ → |qe a b c z' - qe a b c z| ≤ 6 * D * Λ ^ 2 * (z' - z) := by
    intro z z' h1 h2 h3
    have := (convex_Icc z z').norm_image_sub_le_of_norm_hasDerivWithin_le (f := qe a b c)
      (f' := fun z => (b + 2 * c * z) * Real.exp (-z) - qe a b c z) (C := 6 * D * Λ ^ 2)
      (fun y _ => (de y).hasDerivWithinAt) (fun y hy => by
        have y1 : 0 ≤ y := h1.trans hy.1
        have y2 : y ≤ Λ := hy.2.trans h3
        rw [Real.norm_eq_abs]
        have i1 := abs_sub ((b + 2 * c * y) * Real.exp (-y)) (qe a b c y)
        have i2 : |(b + 2 * c * y) * Real.exp (-y)| ≤ 3 * D * Λ ^ 2 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc _ ≤ (3 * D * Λ ^ 2) * 1 := by gcongr; exacts [bnd' y y1 y2, he y y1]
            _ = _ := mul_one _
        have i3 := hC y y1 y2
        linarith) (Set.left_mem_Icc.2 h2) (Set.right_mem_Icc.2 h2)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h2)] at this
  have hF : ∀ z z', 0 ≤ z → z ≤ z' → z' ≤ Λ →
      |qE a b c z' - qE a b c z - (z' - z) * qe a b c z'| ≤ 6 * D * Λ ^ 2 * (z' - z) ^ 2 := by
    intro z z' h1 h2 h3
    rcases h2.eq_or_lt with rfl | h4
    · simp
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope (qE a b c) (qe a b c) h4
      (fun y _ => (dE y).continuousAt.continuousWithinAt) (fun y _ => dE y)
    have h5 : qE a b c z' - qE a b c z = (z' - z) * qe a b c y := by
      rw [hy']; field_simp [(sub_pos.2 h4).ne']
    rw [h5, ← mul_sub, abs_mul, abs_of_pos (sub_pos.2 h4), abs_sub_comm]
    have h6 := hlip y z' (h1.trans hy.1.le) hy.2.le h3
    have h7 : 6 * D * Λ ^ 2 * (z' - y) ≤ 6 * D * Λ ^ 2 * (z' - z) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by positivity)
    calc (z' - z) * |qe a b c z' - qe a b c y| ≤ (z' - z) * (6 * D * Λ ^ 2 * (z' - z)) := by
          have := sub_pos.2 h4
          gcongr; exact h6.trans h7
      _ = _ := by ring
  refine (riemann hη hs (by positivity) (by positivity) hC hF hA hAB hB L hL).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hη.le
  have h1 : 6 * D * Λ ^ 2 * (B - A) ≤ 6 * D * Λ ^ 2 * Λ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 6 * D * Λ ^ 2 ≤ 6 * D * Λ ^ 3 := by gcongr
  nlinarith [mul_nonneg hD (by positivity : 0 ≤ Λ ^ 3)]

end Lower
