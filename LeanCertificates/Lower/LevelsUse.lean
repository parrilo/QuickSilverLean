import LeanCertificates.Lower.Levels

/-! # The restart estimate with explicit constants

For `θ` close to 1 the jump kernel dominates `uf 16 lvl base` times the restart density, with the
rational levels of `Levels.lean`; and `uf` has average at least `.877`. -/

open Finset Filter Topology

namespace Lower

local notation "p₀" => (66783 / 100000 : ℝ)

noncomputable def lvl (j : ℕ) : ℝ := (Fix.lev.getD j 0 : ℕ) / 8192
noncomputable def lbase : ℝ := 7208 / 8192
/-- The independent part of a jump from `x`. -/
noncomputable def ul (x : ℝ) : ℝ := uf 16 lvl lbase x

/-- `(1 - θ^(-b)) / (1 - θ^(-c)) → b / c`. -/
theorem ratio_lim {b c : ℝ} (hc : 0 < c) :
    Tendsto (fun θ : ℝ => (1 - θ ^ (-b)) / (1 - θ ^ (-c))) (𝓝[>] 1) (𝓝 (b / c)) := by
  have hd : ∀ b : ℝ, HasDerivAt (fun θ : ℝ => 1 - θ ^ (-b)) b 1 := fun b => by
    have := (Real.hasDerivAt_rpow_const (x := (1:ℝ)) (p := -b) (Or.inl one_ne_zero)).const_sub 1
    simpa using this
  have hs : ∀ b : ℝ, Tendsto (slope (fun θ : ℝ => 1 - θ ^ (-b)) 1) (𝓝[>] 1) (𝓝 b) := fun b =>
    (hd b).tendsto_slope.mono_left (nhdsWithin_mono (1:ℝ) (s := Set.Ioi 1) (t := {1}ᶜ)
      fun x hx => by have : 1 < x := hx; exact this.ne')
  refine ((hs b).div (hs c) hc.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : (1:ℝ) < θ := hθ
  have : θ - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply, slope_def_field, Real.one_rpow, sub_self, sub_zero]
  rw [div_div_div_cancel_right₀ this]

theorem pow_eq_rpow {θ : ℝ} (hθ : 0 < θ) (j : ℕ) : θ⁻¹ ^ (j + 3) = θ ^ (-((j : ℝ) + 3)) := by
  rw [Real.rpow_neg hθ.le, inv_pow, ← Real.rpow_natCast]; push_cast; rfl

theorem ratio_le {θ b c : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hbc : c ≤ b) :
    1 - θ ^ (-b) ≤ b / c * (1 - θ ^ (-c)) := by
  have h0 : 0 < θ := by linarith
  have h1 := one_add_mul_self_le_rpow_one_add (s := θ ^ (-c) - 1) (p := b / c)
    (by have := Real.rpow_pos_of_pos h0 (-c); linarith) (by rwa [le_div_iff₀ hc, one_mul])
  rw [add_sub_cancel, ← Real.rpow_mul h0.le, show -c * (b / c) = -b by field_simp] at h1
  linarith

theorem uf_shift {A : ℤ × ℕ} {co : List (ℤ × ℕ)} {γ : ℕ → ℝ} {γ' C x : ℝ} (h0 : (A.1 / A.2 : ℝ) = γ' - C)
    (h1 : ∀ j < co.length, ((co.getD j (0, 1)).1 / (co.getD j (0, 1)).2 : ℝ) = γ j - γ') :
    γ' * rq x + ∑ j ∈ range co.length, (γ j - γ') * (cc x j / Hq x)
      = uf co.length (Fix.lvR A co) (A.1 / A.2) x + C * rq x := by
  unfold uf Fix.lvR
  have : ∑ j ∈ range co.length, ((A.1 / A.2 : ℝ) + (co.getD j (0, 1)).1 / (co.getD j (0, 1)).2 - A.1 / A.2)
      * (cc x j / Hq x) = ∑ j ∈ range co.length, (γ j - γ') * (cc x j / Hq x) :=
    sum_congr rfl fun j hj => by rw [add_sub_cancel_left, h1 j (mem_range.1 hj)]
  rw [this, h0]; ring

theorem gen_core {A : ℤ × ℕ} {co : List (ℤ × ℕ)} {γ : ℕ → ℝ} {γ' C c θ z t : ℝ} {W : ℕ} (hc : 0 < c)
    (h0 : (A.1 / A.2 : ℝ) = γ' - C)
    (h1 : ∀ j < co.length, ((co.getD j (0, 1)).1 / (co.getD j (0, 1)).2 : ℝ) = γ j - γ')
    (hθ : 1 < θ) (hz : 0 < z) (ht : 0 < t) (ht1 : θ⁻¹ ^ 3 * t < 1)
    (h : Real.log θ * ∑ i ∈ range (2 * W + 1), Xg θ z i ^ (-p₀)
        * uf co.length (Fix.lvR A co) (A.1 / A.2) (Xg θ z i) ≤ -c)
    (g1 : ∀ j < co.length, 1 - θ⁻¹ ^ (j + 3) ≤ γ j * (1 - θ⁻¹ ^ (j + 3) * t))
    (g2 : ∀ j, co.length ≤ j → 1 - θ⁻¹ ^ (j + 3) ≤ γ' * (1 - θ⁻¹ ^ (j + 3) * t)) :
    Bt (ff p₀ θ z (2 * W + 1)) t ≤ C * FF p₀ θ z (2 * W + 1) := by
  have hl := Real.log_pos hθ
  refine (Bt_le (p := p₀) hθ hz (by omega) ht ht1 g1 g2).2.trans ?_
  have e : ∑ i ∈ range (2 * W + 1), Xg θ z i ^ (-p₀) * (γ' * rq (Xg θ z i)
        + ∑ j ∈ range co.length, (γ j - γ') * (cc (Xg θ z i) j / Hq (Xg θ z i)))
      = ∑ i ∈ range (2 * W + 1), Xg θ z i ^ (-p₀) * uf co.length (Fix.lvR A co) (A.1 / A.2) (Xg θ z i)
        + C * FF p₀ θ z (2 * W + 1) := by
    rw [FF, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [uf_shift h0 h1, oo_succ]; ring
  rw [e]
  have : ∑ i ∈ range (2 * W + 1), Xg θ z i ^ (-p₀)
      * uf co.length (Fix.lvR A co) (A.1 / A.2) (Xg θ z i) ≤ 0 := by
    by_contra hcon
    have := mul_pos hl (not_le.1 hcon)
    linarith
  linarith

theorem pt_end : (Fix.pt 768 (768 * 23)).x = 2 ^ 16 := by rw [Fix.pt_x]; norm_num

/-- The generating function at `θ^p` is at most `C₂` times the total mass. -/
theorem gen_t : ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ (W : ℕ) (z : ℝ), 0 < z → z * θ ^ (W + 1) = 1 → 2 ^ 16 ≤ θ ^ W →
    Bt (ff p₀ θ z (2 * W + 1)) (θ ^ p₀) ≤ 2273 / 2000 * FF p₀ θ z (2 * W + 1) := by
  obtain ⟨c, hc, h⟩ := Fix.aux_sound Fix.check2
  filter_upwards [h, self_mem_nhdsWithin] with θ h hθ0 W z hz hzW hW
  have hθ : (1 : ℝ) < θ := hθ0
  have h0 : 0 < θ := by linarith
  have h1 := h W z hz hzW (le_trans (by norm_num) hW) (by rw [pt_end]; exact hW)
  have hp := params (p := p₀) (by norm_num) (by norm_num) hθ
  have key : ∀ j : ℕ, 1 - θ⁻¹ ^ (j + 3)
      ≤ ((j : ℝ) + 3) / ((j : ℝ) + 3 - p₀) * (1 - θ⁻¹ ^ (j + 3) * θ ^ p₀) := by
    intro j
    have hj : (0 : ℝ) ≤ j := by positivity
    have := ratio_le hθ (b := (j : ℝ) + 3) (c := (j : ℝ) + 3 - p₀) (by linarith) (by norm_num)
    rw [pow_eq_rpow h0, ← Real.rpow_add h0, show -((j : ℝ) + 3) + p₀ = -((j : ℝ) + 3 - p₀) by ring]
    exact this
  refine gen_core (A := Fix.a2) (co := Fix.co2) (γ := fun j => ((j : ℝ) + 3) / ((j : ℝ) + 3 - p₀))
    (γ' := 2700000 / 2633217) hc ?_ ?_ hθ hz (by linarith [hp.2.2.1]) hp.1 h1 (fun j _ => key j) ?_
  · norm_num [Fix.a2]
  · intro j hj
    have hj' : j < 24 := by simpa [Fix.co2] using hj
    have hn : (0 : ℝ) ≤ j := by positivity
    have : (Fix.co2.getD j (0, 1)) = (((100000 * j + 300000) * 2633217 : ℕ)
        - ((2700000 * (100000 * j + 233217) : ℕ) : ℤ), (100000 * j + 233217) * 2633217) := by
      simp [Fix.co2, List.getD_eq_getElem?_getD, hj']
    rw [this]
    have e : (j : ℝ) + 3 - p₀ = (100000 * j + 233217) / 100000 := by ring
    rw [e]; push_cast
    have : (100000 * (j : ℝ) + 233217) ≠ 0 := by positivity
    field_simp; ring
  · intro j hj
    have hj' : 24 ≤ j := by simpa [Fix.co2] using hj
    have hn : (24 : ℝ) ≤ j := by exact_mod_cast hj'
    refine (key j).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · have := hp.1
      have h3 : θ⁻¹ ^ (j + 3) ≤ θ⁻¹ ^ 3 :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hθ.le) (by omega)
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ θ ^ p₀ by linarith [hp.2.2.1])
      linarith

/-- The generating function at `θ^(-m)` is at most `C₁` times the total mass. -/
theorem gen_s : ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ (W : ℕ) (z : ℝ), 0 < z → z * θ ^ (W + 1) = 1 → 2 ^ 16 ≤ θ ^ W →
    Bt (ff p₀ θ z (2 * W + 1)) (θ ^ (267 / 100 : ℝ))⁻¹ ≤ 452 / 625 * FF p₀ θ z (2 * W + 1) := by
  obtain ⟨c, hc, h⟩ := Fix.aux_sound Fix.check1
  have lim : ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ j ∈ range 24, (1 - θ ^ (-((j : ℝ) + 3)))
      / (1 - θ ^ (-((j : ℝ) + 3 + 267 / 100))) < ((j : ℝ) + 3) / ((j : ℝ) + 3 + 267 / 100) + 1 / 1000000 := by
    rw [Filter.eventually_all_finset]
    intro j _
    exact (ratio_lim (b := (j : ℝ) + 3) (c := (j : ℝ) + 3 + 267 / 100) (by positivity)).eventually_lt_const
      (by linarith)
  filter_upwards [h, lim, self_mem_nhdsWithin] with θ h lim hθ0 W z hz hzW hW
  have hθ : (1 : ℝ) < θ := hθ0
  have h0 : 0 < θ := by linarith
  have h1 := h W z hz hzW (le_trans (by norm_num) hW) (by rw [pt_end]; exact hW)
  have hs : 0 < (θ ^ (267 / 100 : ℝ))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos h0 _)
  have hs1 : (θ ^ (267 / 100 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hθ.le (by norm_num))
  have hu3 : θ⁻¹ ^ 3 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hθ) (by norm_num)
  have hu30 : 0 < θ⁻¹ ^ 3 := by positivity
  refine gen_core (A := Fix.a1) (co := Fix.co1)
    (γ := fun j => ((j : ℝ) + 3) / ((j : ℝ) + 3 + 267 / 100) + 1 / 1000000) (γ' := 1) hc ?_ ?_ hθ hz hs
    (by nlinarith) h1 ?_ ?_
  · norm_num [Fix.a1]
  · intro j hj
    have hj' : j < 24 := by simpa [Fix.co1] using hj
    have : (Fix.co1.getD j (0, 1)) = (((100 * j + 567 : ℕ) : ℤ) - 267000000, (100 * j + 567) * 1000000) := by
      simp [Fix.co1, List.getD_eq_getElem?_getD, hj']
    rw [this]
    have e : (j : ℝ) + 3 + 267 / 100 = (100 * j + 567) / 100 := by ring
    rw [e]; push_cast
    have : (100 * (j : ℝ) + 567) ≠ 0 := by positivity
    field_simp; ring
  · intro j hj
    have hj' : j < 24 := by simpa [Fix.co1] using hj
    have := lim j (mem_range.2 hj')
    have hd : 0 < 1 - θ ^ (-((j : ℝ) + 3 + 267 / 100)) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg hθ (show -((j : ℝ) + 3 + 267 / 100) < 0 by
        have : (0 : ℝ) ≤ j := by positivity
        linarith)
      linarith
    rw [div_lt_iff₀ hd] at this
    rw [pow_eq_rpow h0, ← Real.rpow_neg h0.le, ← Real.rpow_add h0,
      show -((j : ℝ) + 3) + -(267 / 100) = -((j : ℝ) + 3 + 267 / 100) by ring]
    exact this.le
  · intro j _
    have : 0 < θ⁻¹ ^ (j + 3) := by positivity
    nlinarith

end Lower
