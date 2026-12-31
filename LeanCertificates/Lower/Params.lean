import LeanCertificates.Lower.Rates

/-! # The atoms can be chosen so that all sums are close to their integrals -/

open Finset

namespace Lower

/-- `e^(y-x) (y²/2 - y + 1)`: crossing mass with overshoot `≤ y` at scaled step `x`, plus `e^(-x)`. -/
noncomputable def Ph (x y : ℝ) : ℝ := Real.exp (y - x) * (y ^ 2 / 2 - y + 1)

theorem Ph_qE (x z : ℝ) : qE (x ^ 2 / 2) (-x) (1 / 2) z = -Ph x (x - z) := by
  unfold qE Ph; rw [show x - z - x = -z by ring]; ring

theorem Ph_deriv (x y : ℝ) : HasDerivAt (Ph x) (Real.exp (y - x) * (y ^ 2 / 2)) y := by
  have h1 : HasDerivAt (fun y => Real.exp (y - x)) (Real.exp (y - x) * 1) y :=
    ((hasDerivAt_id y).sub_const x).exp
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y + 1) (2 * y ^ (2 - 1) * 1 / 2 - 1) y :=
    ((((hasDerivAt_id y).pow 2).div_const 2).sub (hasDerivAt_id y)).add_const 1
  refine (h1.mul h2).congr_deriv ?_
  ring

theorem Ph_mono (x : ℝ) : Monotone (Ph x) :=
  monotone_of_hasDerivAt_nonneg (Ph_deriv x) fun y => by positivity

/-- Mean value bounds for the crossing mass. -/
theorem Ph_slope {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (Real.exp (a - x) * (a ^ 2 / 2)) ≤ Ph x b - Ph x a ∧
      Ph x b - Ph x a ≤ (b - a) * (Real.exp (b - x) * (b ^ 2 / 2)) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (Ph x) (fun y => Real.exp (y - x) * (y ^ 2 / 2)) h
    (fun y _ => (Ph_deriv x y).continuousAt.continuousWithinAt) (fun y _ => Ph_deriv x y)
  have hd := sub_pos.2 h
  have e : Ph x b - Ph x a = (b - a) * (Real.exp (c - x) * (c ^ 2 / 2)) := by
    rw [hc']; field_simp
  have hc0 : 0 ≤ c := ha.trans hc.1.le
  rw [e]
  constructor <;> gcongr <;> linarith [hc.1, hc.2]

section
variable {η : ℝ} {L : ℕ} {Λ : ℝ}

theorem Zg_le (hη : 0 < η) (hΛ : 1 ≤ Λ) (hL : η * L = Λ) : Zg η L ≤ 1 + η * (18 * Λ ^ 3) := by
  have h := riemann_qe (a := 0) (b := 0) (c := 1 / 2) (D := 1) (by simp) (by simp)
    (by rw [abs_of_pos] <;> norm_num) hΛ hη (s := 0) le_rfl (A := 0) (B := Λ) le_rfl (by linarith)
    le_rfl L (by linarith)
  have e : ∑ l ∈ range L, (if 0 < η * ((l : ℝ) + 1) - 0 ∧ η * ((l : ℝ) + 1) - 0 ≤ Λ then
      η * qe 0 0 (1 / 2) (η * (l + 1) - 0) else 0) = Zg η L := by
    refine sum_congr rfl fun l hl => ?_
    have h1 : η * ((l : ℝ) + 1) ≤ Λ := by
      rw [← hL]; gcongr; exact_mod_cast mem_range.1 hl
    have h2 : 0 < η * ((l : ℝ) + 1) := by positivity
    rw [ite_eq_left ⟨by simpa using h2, by simpa using h1⟩]
    unfold qe zeta; ring_nf
  rw [e] at h
  have h1 := (abs_le.1 h).2
  have h2 : qE 0 0 (1 / 2) Λ ≤ 0 := by
    unfold qE
    have := Real.exp_pos (-Λ)
    have h3 : 0 ≤ 1 + Λ + Λ ^ 2 / 2 := by positivity
    nlinarith
  have h3 : qE 0 0 (1 / 2) 0 = -1 := by unfold qE; simp
  rw [h3] at h1; linarith

/-- The cost of all starting times of rate `v`. -/
theorem initial_le (hη : 0 < η) (hΛ : 1 ≤ Λ) (hL : η * L = Λ) {v : ℝ} (hv : 0 < v) :
    ∑ l ∈ range L, η * (v ^ 2 / 2 * Real.exp (-zeta η l)) * (zeta η l / v)
      ≤ v / 2 * (1 + η * (18 * Λ ^ 3)) := by
  have h := riemann_qe (a := 0) (b := 1) (c := 0) (D := 1) (by simp) (by simp) (by simp) hΛ hη
    (s := 0) le_rfl (A := 0) (B := Λ) le_rfl (by linarith) le_rfl L (by linarith)
  have e : ∑ l ∈ range L, η * (v ^ 2 / 2 * Real.exp (-zeta η l)) * (zeta η l / v)
      = v / 2 * ∑ l ∈ range L, (if 0 < η * ((l : ℝ) + 1) - 0 ∧ η * ((l : ℝ) + 1) - 0 ≤ Λ then
          η * qe 0 1 0 (η * (l + 1) - 0) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have h1 : η * ((l : ℝ) + 1) ≤ Λ := by
      rw [← hL]; gcongr; exact_mod_cast mem_range.1 hl
    have h2 : 0 < η * ((l : ℝ) + 1) := by positivity
    rw [ite_eq_left ⟨by simpa using h2, by simpa using h1⟩]
    unfold qe zeta; rw [sub_zero]; field_simp; ring
  rw [e]
  gcongr
  have h1 := (abs_le.1 h).2
  have h2 : qE 0 1 0 Λ ≤ 0 := by
    unfold qE
    have := Real.exp_pos (-Λ)
    nlinarith
  have h3 : qE 0 1 0 0 = -1 := by unfold qE; simp
  rw [h3] at h1; linarith

theorem terminal_ge (Y : List (ℝ × ℝ)) (hη : 0 < η) (hL : η * L = Λ) {R δ v s : ℝ} (hR : 1 ≤ R)
    (hv : 0 < v) (hvR : v ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 < δ) (hδR : R * δ ≤ 1)
    (hΛ : R + 1 ≤ Λ) (n : ℕ) :
    v / 2 * (1 - R * δ - 2 / (Λ - R) - η * (18 * Λ ^ 3)) ≤ Gv Y η L δ n v s [] := by
  have hvs : v * s ≤ R := by nlinarith
  have h := riemann_qe (a := 0) (b := 1) (c := 0) (D := 1) (Λ := Λ) (by simp) (by simp) (by simp)
    (by linarith) hη (s := v * s) (by positivity) (A := R * δ) (B := Λ - R) (by positivity)
    (by linarith) (by linarith) L (by linarith)
  have e : v / 2 * ∑ l ∈ range L, (if R * δ < η * ((l : ℝ) + 1) - v * s
      ∧ η * ((l : ℝ) + 1) - v * s ≤ Λ - R then η * qe 0 1 0 (η * (l + 1) - v * s) else 0)
        ≤ Gv Y η L δ n v s [] := by
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    have h3 : zeta η l / v - s = (zeta η l - v * s) / v := by field_simp
    simp only [Qv]
    by_cases h1 : R * δ < η * ((l : ℝ) + 1) - v * s ∧ η * ((l : ℝ) + 1) - v * s ≤ Λ - R
    · have h2 : s + δ ≤ zeta η l / v := by
        rw [← sub_nonneg, show zeta η l / v - (s + δ) = (zeta η l - v * s - v * δ) / v by field_simp; ring]
        have : v * δ ≤ R * δ := by gcongr
        have h4 := h1.1
        unfold zeta
        exact div_nonneg (by linarith) hv.le
      rw [ite_eq_left h1, ite_eq_left h2, h3]
      unfold qe zeta; apply le_of_eq; field_simp; ring
    · rw [ite_eq_right h1, mul_zero]
      split_ifs with h2
      · have : 0 ≤ zeta η l / v - s := by linarith
        positivity
      · exact le_rfl
  refine le_trans ?_ e
  gcongr
  have h1 := (abs_le.1 h).1
  have h2 : -(2 / (Λ - R)) ≤ qE 0 1 0 (Λ - R) := by
    set B := Λ - R
    have hB : 0 < B := by simp only [B]; linarith
    have h3 : (1 + B) * Real.exp (-B) ≤ 2 / B := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hB]
      have := Real.quadratic_le_exp_of_nonneg hB.le
      nlinarith
    unfold qE; linarith
  have h3 : qE 0 1 0 (R * δ) ≤ -(1 - R * δ) := by
    have h4 := Real.add_one_le_exp (-(R * δ))
    have h5 : 0 ≤ R * δ := by positivity
    unfold qE; nlinarith
  linarith

/-- Crossing mass with overshoot in `[y₀, y₁)`. -/
theorem mass_ge (hη : 0 < η) (hL : η * L = Λ) {R δ v s h y₀ y₁ : ℝ} (hR : 1 ≤ R)
    (hv : 0 < v) (hvR : v ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hδ : 0 < δ)
    (hΛ : 2 * R ≤ Λ) (hy0 : 0 ≤ y₀) (hy : y₀ ≤ y₁) :
    Ph (v * h) (min (v * h) y₁) - Ph (v * h) (min (v * h) y₀) - (η * (18 * R ^ 2 * Λ ^ 3)
        + R ^ 3 * δ)
      ≤ ∑ l ∈ range L, (if (s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h) ∧
          (y₀ ≤ v * h - (zeta η l - v * s) ∧ v * h - (zeta η l - v * s) < y₁) then
          η * ((v * h - (zeta η l - v * s)) ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) else 0) := by
  set x := v * h with hx
  have hx0 : 0 ≤ x := by positivity
  have hxR : x ≤ R := by nlinarith
  have hvs : v * s ≤ R := by nlinarith
  have hvs0 : 0 ≤ v * s := by positivity
  have hvδ : 0 < v * δ := by positivity
  have hvδR : v * δ ≤ R * δ := by gcongr
  -- the crossing mass is Lipschitz with constant `R²/2`
  have lip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x → Ph x b - Ph x a ≤ R ^ 2 / 2 * (b - a) := by
    intro a b ha hab hb
    refine (Ph_slope (x := x) ha hab).2.trans ?_
    have h1 : Real.exp (b - x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : b ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (b - a) * (Real.exp (b - x) * (b ^ 2 / 2)) ≤ (b - a) * (1 * (R ^ 2 / 2)) := by
          have := sub_nonneg.2 hab; gcongr
      _ = _ := by ring
  set B' := min (x - v * δ) y₁ with hB'
  set A' := max (v * δ) y₀ with hA'
  have hRδ : R ^ 2 / 2 * (v * δ) ≤ R ^ 3 * δ / 2 := by
    calc R ^ 2 / 2 * (v * δ) ≤ R ^ 2 / 2 * (R * δ) := by gcongr
      _ = _ := by ring
  have hnn : 0 ≤ ∑ l ∈ range L, (if (s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h) ∧
      (y₀ ≤ x - (zeta η l - v * s) ∧ x - (zeta η l - v * s) < y₁) then
      η * ((x - (zeta η l - v * s)) ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) else 0) :=
    sum_nonneg fun l _ => by split_ifs <;> positivity
  have hE : 0 ≤ η * (18 * R ^ 2 * Λ ^ 3) := by
    have : 0 ≤ Λ := by linarith
    positivity
  have m0 : 0 ≤ min x y₀ := le_min hx0 hy0
  have m1 : min x y₀ ≤ min x y₁ := min_le_min le_rfl hy
  rcases lt_or_ge B' A' with hBA | hAB
  · -- degenerate interval
    have h1 : min x y₁ - min x y₀ ≤ 2 * (v * δ) := by
      rcases min_cases (x - v * δ) y₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (v * δ) y₀ with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases min_cases x y₁ with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases min_cases x y₀ with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      rw [hB', hA', h1, h2] at hBA <;> rw [h3, h4] <;> linarith
    have h2 := lip _ _ m0 m1 (min_le_left _ _)
    have h3 : R ^ 2 / 2 * (min x y₁ - min x y₀) ≤ R ^ 2 / 2 * (2 * (v * δ)) := by gcongr
    linarith
  · have hA'0 : 0 < A' := lt_of_lt_of_le hvδ (le_max_left _ _)
    have hB'x : B' ≤ x - v * δ := min_le_left _ _
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hq := riemann_qe (a := x ^ 2 / 2) (b := -x) (c := 1 / 2) (D := R ^ 2) (Λ := Λ)
      (by rw [abs_of_nonneg (by positivity)]
          have : x ^ 2 ≤ R ^ 2 := by gcongr
          linarith [sq_nonneg x])
      (by rw [abs_neg, abs_of_nonneg hx0]; linarith)
      (by rw [abs_of_pos (by norm_num)]; nlinarith) (by linarith) hη (s := v * s) hvs0
      (A := x - B') (B := x - A') (by linarith) (by linarith) (by linarith) L (by linarith)
    rw [Ph_qE, Ph_qE, sub_sub_cancel, sub_sub_cancel] at hq
    have h1 := (abs_le.1 hq).1
    have a1 : Ph x (min x y₁) - Ph x B' ≤ R ^ 2 / 2 * (v * δ) := by
      have hb : B' ≤ min x y₁ := le_min (by linarith) (min_le_right _ _)
      refine (lip B' _ (by linarith) hb (min_le_left _ _)).trans ?_
      gcongr
      rcases min_cases (x - v * δ) y₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hB', h1]
      · linarith [min_le_left x y₁]
      · linarith [min_le_right x y₁]
    have a2 : Ph x A' - Ph x (min x y₀) ≤ R ^ 2 / 2 * (v * δ) := by
      have hA'x : A' ≤ x := by linarith
      have hb : min x y₀ ≤ A' := (min_le_right _ _).trans (le_max_right _ _)
      refine (lip _ A' m0 hb hA'x).trans ?_
      gcongr
      have hy0x : y₀ ≤ x := (le_max_right _ _).trans hA'x
      rw [min_eq_right hy0x]
      rcases max_cases (v * δ) y₀ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hA', h1] <;> linarith
    have e : ∑ l ∈ range L, (if x - B' < η * ((l : ℝ) + 1) - v * s
        ∧ η * ((l : ℝ) + 1) - v * s ≤ x - A' then
          η * qe (x ^ 2 / 2) (-x) (1 / 2) (η * (l + 1) - v * s) else 0)
        ≤ ∑ l ∈ range L, (if (s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h) ∧
          (y₀ ≤ x - (zeta η l - v * s) ∧ x - (zeta η l - v * s) < y₁) then
          η * ((x - (zeta η l - v * s)) ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) else 0) := by
      refine sum_le_sum fun l _ => ?_
      by_cases h2 : x - B' < η * ((l : ℝ) + 1) - v * s ∧ η * ((l : ℝ) + 1) - v * s ≤ x - A'
      · have b1 := (le_max_left (v * δ) y₀).trans (show A' ≤ _ from by linarith [h2.2] : A' ≤ x - (η * ((l : ℝ) + 1) - v * s))
        have b2 := (le_max_right (v * δ) y₀).trans (show A' ≤ _ from by linarith [h2.2] : A' ≤ x - (η * ((l : ℝ) + 1) - v * s))
        have b3 : x - (η * ((l : ℝ) + 1) - v * s) < y₁ := by linarith [h2.1, min_le_right (x - v * δ) y₁]
        have h3 : s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h := by
          unfold zeta
          constructor
          · rw [le_div_iff₀ hv]; linarith [h2.1]
          · rw [← le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ hv]; linarith
        rw [ite_eq_left h2, ite_eq_left ⟨h3, b2, b3⟩]
        unfold qe zeta; apply le_of_eq; ring
      · rw [ite_eq_right h2]
        split_ifs
        · positivity
        · exact le_rfl
    linarith

end
end Lower
