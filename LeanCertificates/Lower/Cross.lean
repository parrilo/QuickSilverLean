import LeanCertificates.Lower.Restart
import LeanCertificates.Lower.Rates

/-! # One large step for the timers with finitely many atoms -/

open Finset PowerSeries

namespace Lower

theorem Mk_pos {u x : ℝ} (hu : 0 < u) (hu1 : u < 1) (hx : 0 < x) (k : ℕ) : 0 < Mk u x k := by
  have h1 : x * u ^ (k + 1) < x * u ^ k :=
    mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hu hu1 (by omega)) hx
  have h2 := (Ph_slope (x := x) (a := x * u ^ (k + 1)) (b := x * u ^ k) (by positivity) h1.le).1
  refine lt_of_lt_of_le (mul_pos (sub_pos.2 h1) ?_) h2
  positivity

section
variable {p θ z : ℝ} {P : ℕ} (hp : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) (hz : 0 < z) (hP : 0 < P)
include hp hp1 hθ hz hP

theorem yy_pos (m : ℕ) : 0 < yy p θ z P m := by
  have h0 : 0 < θ := by linarith
  obtain ⟨a1, -, -, -⟩ := params hp hp1 hθ
  have hl : ∀ j, 0 < oo p θ z (j + 1) - θ⁻¹ ^ 3 * oo p θ z j := fun j => by
    have h1 := oo_down (p := p) hθ hz j
    have h2 := oo_pos (p := p) hθ hz (j + 1)
    have h3 : θ⁻¹ ^ 3 * oo p θ z j ≤ θ⁻¹ ^ 3 * (θ ^ p * oo p θ z (j + 1)) := by gcongr
    nlinarith
  have hd := d_nonneg (ff_zero (p := p) hθ hz hP) (by positivity : 0 ≤ θ⁻¹ ^ 3) (ff_succ hθ hz)
  have hd0 : 0 < coeff 0 (dS (ff p θ z P) (θ⁻¹ ^ 3)) := by
    have h := conv_d (s := θ⁻¹ ^ 3) (ff_zero (p := p) hθ hz hP) 0
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.sub_zero] at h
    exact (mul_pos_iff_of_pos_left (ff_zero (p := p) hθ hz hP)).1 (by rw [h]; exact one_pos)
  rw [yy, y_eq]
  exact sum_pos' (fun k _ => mul_nonneg (hd k) (hl _).le)
    ⟨0, by simp, mul_pos hd0 (by simpa using hl m)⟩

/-- The restart law as a finite list. -/
noncomputable def Yl (p θ z : ℝ) (P : ℕ) : List (ℝ × ℝ) :=
  (List.range P).map fun m => (yy p θ z P m / ∑ m ∈ range P, yy p θ z P m, Xg θ z m)

theorem Yl_law : Law (Yl p θ z P) := by
  have hS : 0 < ∑ m ∈ range P, yy p θ z P m :=
    sum_pos (fun m _ => yy_pos hp hp1 hθ hz hP m) ⟨0, by simpa using hP⟩
  constructor
  · intro a ha
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨div_pos (yy_pos hp hp1 hθ hz hP m) hS, Xg_pos hθ hz m⟩
  · rw [Yl, List.map_map, list_range_sum]
    simp only [Function.comp]
    rw [← Finset.sum_div, div_self hS.ne']

set_option maxHeartbeats 2000000 in
theorem cross {η δ Λ V ε D μ h' h₀ : ℝ} {L a b k : ℕ} {h : List ℝ} {A : ℕ → ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hΛ : η * L = Λ) (hV : 1 ≤ V) (hVΛ : 2 * V ≤ Λ) (_hθ2 : θ ≤ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (e1 : 3 * V * (θ - 1) ≤ ε / 4) (e2 : η * (18 * Λ ^ 3) ≤ ε / 8)
    (e3 : η * (18 * V ^ 2 * Λ ^ 3) + V ^ 3 * δ ≤ ε / 8 * μ)
    (hμ : ∀ i ∈ Ico a b, ∀ k < b, μ ≤ Mk θ⁻¹ (Xg θ z i) k)
    (hh' : 0 < h') (hh1 : h' ≤ h₀) (hh2 : h₀ ≤ θ * h') (hh3 : h₀ ≤ 1)
    (hbV : ∀ i ∈ Ico a b, θ * Xg θ z i / h' ≤ V) (hbP : b ≤ P)
    (hD : ∑ m ∈ range P, yy p θ z P m ≤ D)
    (h0 : ∀ t ∈ h, 0 ≤ t) (hA0 : ∀ j ∈ Ico a b, 0 ≤ A j)
    (hA : ∀ j ∈ Ico a b, ∀ v s, Xg θ z j / h' ≤ v → v ≤ θ * Xg θ z j / h' → 0 ≤ s → s + h.sum ≤ 1 →
      A j ≤ Gv (Yl p θ z P) η L δ k v s h) :
    ∀ i ∈ Ico a b, ∀ v s, Xg θ z i / h' ≤ v → v ≤ θ * Xg θ z i / h' → 0 ≤ s → s + (h₀ :: h).sum ≤ 1 →
      Hq (Xg θ z i) * Real.exp (-ε) * ((1 - rq (Xg θ z i)) * A i
        + ∑ j ∈ Ico a b, kap p θ z P i j / D * A j) ≤ Gv (Yl p θ z P) η L δ (k + 1) v s (h₀ :: h) := by
  intro i hi v s hv1 hv2 hs hsum
  have hθ0 : 0 < θ := by linarith
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hY := Yl_law hp hp1 hθ hz hP
  have hX := Xg_pos hθ hz i
  set X := Xg θ z i with hXd
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv1
  have hvV : v ≤ V := hv2.trans (hbV i hi)
  have hsum0 : 0 ≤ h.sum := List.sum_nonneg h0
  rw [List.sum_cons] at hsum
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp at hΛ; linarith
    · exact h
  have hvh1 : X ≤ v * h' := by rwa [div_le_iff₀ hh'] at hv1
  have hvh2 : v * h' ≤ θ * X := by rwa [le_div_iff₀ hh'] at hv2
  have hXV : X ≤ V := by
    have h1 := hbV i hi
    rw [div_le_iff₀ hh'] at h1
    have : h' ≤ 1 := hh1.trans hh3
    nlinarith
  -- total loss in the exponent
  have hexp : v * h₀ - X ≤ ε / 4 := by
    have h1 : v * h₀ ≤ θ * (θ * X) := by
      calc _ ≤ v * (θ * h') := by gcongr
        _ = θ * (v * h') := by ring
        _ ≤ _ := by gcongr
    have h2 : (θ - 1) * X ≤ (θ - 1) * V := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 hθ.le) hX.le]
  have hE : 1 - ε / 4 ≤ Real.exp (-(v * h₀ - X)) := by
    have := Real.add_one_le_exp (-(v * h₀ - X)); linarith
  have hexpε : Real.exp (-ε) ≤ 1 - ε / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp ε
    nlinarith
  have hstep := Gv_step hY hη hL hδ k hv (s := s) (h₀ := h₀) h0 (hh'.le.trans hh1)
  refine le_trans ?_ hstep
  rw [mul_add]
  have hZ := Zg_pos hη hL
  have hZ1 : Zg η L ≤ 1 + ε / 8 := (Zg_le hη (by linarith) hΛ).trans (by linarith)
  refine add_le_add ?_ ?_
  · -- survival
    have h1 : A i ≤ Gv (Yl p θ z P) η L δ (k + 1) v (s + h₀) h :=
      (hA i hi v (s + h₀) hv1 hv2 (by linarith) (by linarith)).trans (Gv_mono hY hη hL hδ.le k h0)
    have h2 : Hq X * Real.exp (-ε) * ((1 - rq X) * A i) = Real.exp (-ε) * Real.exp (-X) * A i := by
      rw [one_sub_rq]; field_simp [(Hq_pos X).ne']
    rw [h2, ← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h1 (hA0 i hi) (Real.exp_pos _).le
  · -- crossings
    set Sy := ∑ m ∈ range P, yy p θ z P m with hSy
    have hS : 0 < Sy := sum_pos (fun m _ => yy_pos hp hp1 hθ hz hP m) ⟨0, by simpa using hP⟩
    let q : ℕ → ℝ := fun κ => ∑ m ∈ range P, if m + κ ∈ Ico a b then yy p θ z P m / Sy * A (m + κ) else 0
    have hq0 : ∀ κ, 0 ≤ q κ := fun κ => sum_nonneg fun m _ => by
      split_ifs with h
      · exact mul_nonneg (div_nonneg (yy_pos hp hp1 hθ hz hP m).le hS.le) (hA0 _ h)
      · exact le_rfl
    -- value after a crossing whose overshoot lies in cell `κ`
    have hland : ∀ κ : ℕ, ∀ c : ℝ, h' * θ⁻¹ ^ (κ + 1) ≤ c → c ≤ h' * θ⁻¹ ^ κ →
        q κ ≤ ((Yl p θ z P).map fun b => b.1 * Gv (Yl p θ z P) η L δ k (b.2 / c) 0 h).sum := by
      intro κ c hc1 hc2
      have hc : 0 < c := lt_of_lt_of_le (by positivity) hc1
      conv_rhs => rw [Yl, List.map_map, list_range_sum]
      refine sum_le_sum fun m _ => ?_
      simp only [Function.comp]
      have hw : 0 ≤ yy p θ z P m / Sy := div_nonneg (yy_pos hp hp1 hθ hz hP m).le hS.le
      have hXm := Xg_pos hθ hz m
      split_ifs with hm
      · refine mul_le_mul_of_nonneg_left (hA _ hm _ 0 ?_ ?_ le_rfl (by linarith)) hw
        · have e : Xg θ z (m + κ) / h' = Xg θ z m / (h' * θ⁻¹ ^ κ) := by
            unfold Xg; rw [inv_pow]; field_simp; ring
          rw [e]; gcongr
        · have e : θ * Xg θ z (m + κ) / h' = Xg θ z m / (h' * θ⁻¹ ^ (κ + 1)) := by
            unfold Xg; rw [inv_pow]; field_simp; ring
          rw [e]; gcongr
      · exact mul_nonneg hw (Gv_nonneg hY hη hL hδ.le k h0)
    set w : ℕ → ℝ := fun l => η * ((v * h₀ - (zeta η l - v * s)) ^ 2 / 2
      * Real.exp (-(zeta η l - v * s))) with hw
    -- mass of each cell
    have hmass : ∀ κ < b, (1 - 3 * ε / 8) * Mk θ⁻¹ X κ ≤ ∑ l ∈ range L,
        (if (s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h₀) ∧
          (v * h' * θ⁻¹ ^ (κ + 1) ≤ v * h₀ - (zeta η l - v * s) ∧
            v * h₀ - (zeta η l - v * s) < v * h' * θ⁻¹ ^ κ) then w l else 0) := by
      intro κ hκ
      have hvh' : 0 < v * h' := by positivity
      have hpow : θ⁻¹ ^ (κ + 1) ≤ θ⁻¹ ^ κ := pow_le_pow_of_le_one hu0.le hu1.le (by omega)
      have hpow1 : θ⁻¹ ^ κ ≤ 1 := pow_le_one₀ hu0.le hu1.le
      have hvh0 : v * h' ≤ v * h₀ := by gcongr
      have m1 := mass_ge (y₀ := v * h' * θ⁻¹ ^ (κ + 1)) (y₁ := v * h' * θ⁻¹ ^ κ) (δ := δ) (h := h₀)
        (s := s) hη hΛ hV hv hvV hs (by linarith) (hh'.le.trans hh1) hh3 hδ hVΛ (by positivity)
        (by gcongr)
      rw [min_eq_right (by nlinarith : v * h' * θ⁻¹ ^ κ ≤ v * h₀),
        min_eq_right (by nlinarith : v * h' * θ⁻¹ ^ (κ + 1) ≤ v * h₀)] at m1
      refine le_trans ?_ m1
      have hr : 1 ≤ v * h' / X := (one_le_div hX).2 hvh1
      have m2 := mass_rate (x := X) (u := v * h' / X) (a := X * θ⁻¹ ^ (κ + 1)) (b := X * θ⁻¹ ^ κ) hr
        (by positivity) (by gcongr)
      have r1 : v * h' / X * X = v * h' := by field_simp
      have r2 : ∀ j : ℕ, v * h' / X * (X * θ⁻¹ ^ j) = v * h' * θ⁻¹ ^ j := fun j => by field_simp
      rw [r1, r2, r2] at m2
      change _ * Mk θ⁻¹ X κ ≤ _ at m2
      rw [Ph_step (v * h') (v * h₀), Ph_step (v * h') (v * h₀) (v * h' * θ⁻¹ ^ (κ + 1)), ← mul_sub]
      have m3 : Real.exp (-(v * h₀ - X)) * Mk θ⁻¹ X κ ≤ Real.exp (-(v * h₀ - v * h'))
          * (Ph (v * h') (v * h' * θ⁻¹ ^ κ) - Ph (v * h') (v * h' * θ⁻¹ ^ (κ + 1))) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m2 (Real.exp_pos _).le)
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; field_simp; ring
      have m4 := hμ i hi κ hκ
      have m5 : 0 < Mk θ⁻¹ X κ := Mk_pos hu0 hu1 hX κ
      have m6 := mul_le_mul_of_nonneg_right hE m5.le
      have m7 := mul_le_mul_of_nonneg_left m4 (by positivity : 0 ≤ ε / 8)
      linarith
    -- collect the cells
    have hcollect : ∑ κ ∈ range b, q κ / Zg η L * ((1 - 3 * ε / 8) * Mk θ⁻¹ X κ)
        ≤ ∑ l ∈ range L, (if s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h₀ then
          η * (v ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) * ((h₀ - (zeta η l / v - s)) ^ 2 / Zg η L
            * ((Yl p θ z P).map fun b => b.1 * Gv (Yl p θ z P) η L δ k
              (b.2 / (h₀ - (zeta η l / v - s))) 0 h).sum) else 0) := by
      refine (sum_le_sum fun κ hκ => mul_le_mul_of_nonneg_left (hmass κ (mem_range.1 hκ))
        (div_nonneg (hq0 κ) hZ.le)).trans ?_
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      by_cases hl : s + δ ≤ zeta η l / v ∧ zeta η l / v - s + δ ≤ h₀
      · rw [ite_eq_left hl]
        set c := h₀ - (zeta η l / v - s) with hc
        have hyc : v * h₀ - (zeta η l - v * s) = v * c := by rw [hc]; field_simp
        have hw' : w l = η * (v ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) * c ^ 2 := by
          simp only [hw, hyc]; ring
        have hw0 : 0 ≤ w l := by rw [hw']; positivity
        have hS0 : 0 ≤ ((Yl p θ z P).map fun b => b.1 * Gv (Yl p θ z P) η L δ k (b.2 / c) 0 h).sum := by
          refine List.sum_nonneg fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact mul_nonneg (hY.pos y hy).1.le (Gv_nonneg hY hη hL hδ.le k h0)
        set VV := ((Yl p θ z P).map fun b => b.1 * Gv (Yl p θ z P) η L δ k (b.2 / c) 0 h).sum with hVV
        have e : η * (v ^ 2 / 2 * Real.exp (-(zeta η l - v * s))) * (c ^ 2 / Zg η L * VV)
            = VV / Zg η L * w l := by rw [hw']; ring
        rw [e]
        have hlt : ∀ κ, (v * h' * θ⁻¹ ^ (κ + 1) ≤ v * c ∧ v * c < v * h' * θ⁻¹ ^ κ) ↔
            (h' * θ⁻¹ ^ (κ + 1) ≤ c ∧ c < h' * θ⁻¹ ^ κ) := fun κ => by
          rw [mul_assoc, mul_assoc, mul_le_mul_iff_right₀ hv, mul_lt_mul_iff_right₀ hv]
        simp only [hl, true_and, hyc, hlt]
        by_cases hex : ∃ κ ∈ range b, h' * θ⁻¹ ^ (κ + 1) ≤ c ∧ c < h' * θ⁻¹ ^ κ
        · obtain ⟨κ, hκ, hκ1, hκ2⟩ := hex
          rw [sum_eq_single_of_mem κ hκ]
          · simp only [hκ1, hκ2, and_self, ite_true]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (hland κ c hκ1 hκ2.le) hZ.le) hw0
          · intro κ' _ hne
            rw [ite_eq_right, mul_zero]
            rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne hne with h3 | h3
            · have : θ⁻¹ ^ κ ≤ θ⁻¹ ^ (κ' + 1) := pow_le_pow_of_le_one hu0.le hu1.le h3
              have := mul_le_mul_of_nonneg_left this hh'.le
              linarith
            · have : θ⁻¹ ^ κ' ≤ θ⁻¹ ^ (κ + 1) := pow_le_pow_of_le_one hu0.le hu1.le h3
              have := mul_le_mul_of_nonneg_left this hh'.le
              linarith
        · push Not at hex
          rw [sum_eq_zero]
          · exact mul_nonneg (div_nonneg hS0 hZ.le) hw0
          · intro κ hκ
            rw [ite_eq_right, mul_zero]
            rintro ⟨h1, h2⟩
            exact absurd h2 (not_lt.2 (hex κ hκ h1))
      · rw [ite_eq_right hl]
        refine le_of_eq (sum_eq_zero fun κ _ => ?_)
        rw [ite_eq_right fun h => hl h.1, mul_zero]
    refine le_trans ?_ hcollect
    -- algebra: exchange the two sums
    have hswap : ∑ κ ∈ range b, q κ * Mk θ⁻¹ X κ
        = Hq X * ∑ j ∈ Ico a b, kap p θ z P i j / Sy * A j := by
      have h1 : ∀ κ ∈ range b, q κ = ∑ j ∈ Ico a b,
          if κ ≤ j then yy p θ z P (j - κ) / Sy * A j else 0 := by
        intro κ _
        simp only [q]
        rw [← sum_filter, ← sum_filter]
        refine sum_bij' (fun m _ => m + κ) (fun j _ => j - κ) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_filter, mem_range, mem_Ico] at hm ⊢; omega
        · intro j hj
          simp only [mem_filter, mem_range, mem_Ico] at hj ⊢
          exact ⟨by omega, by omega, by omega⟩
        · intro m _; simp
        · intro j hj; simp only [mem_filter] at hj; exact Nat.sub_add_cancel hj.2
        · intro m _; simp
      rw [sum_congr rfl fun κ hκ => by rw [h1 κ hκ, sum_mul], sum_comm, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j < b := (mem_Ico.1 hj).2
      rw [kap, Finset.sum_div, sum_mul, mul_sum]
      have h2 : ∑ κ ∈ range b, (if κ ≤ j then yy p θ z P (j - κ) / Sy * A j else 0) * Mk θ⁻¹ X κ
          = ∑ κ ∈ range (j + 1), yy p θ z P (j - κ) / Sy * A j * Mk θ⁻¹ X κ := by
        simp only [ite_mul, zero_mul]
        rw [← sum_filter]
        congr 1; ext κ; simp only [mem_filter, mem_range]; omega
      rw [h2]
      refine sum_congr rfl fun κ _ => ?_
      have := (Hq_pos X).ne'
      change _ = Hq X * (Mk θ⁻¹ X κ / Hq X * yy p θ z P (j - κ) / Sy * A j)
      field_simp
    have hT0 : 0 ≤ ∑ κ ∈ range b, q κ * Mk θ⁻¹ X κ :=
      sum_nonneg fun κ _ => mul_nonneg (hq0 κ) (Mk_pos hu0 hu1 hX κ).le
    have hkap0 : ∀ j, 0 ≤ kap p θ z P i j := fun j => sum_nonneg fun k _ =>
      mul_nonneg (div_nonneg (Mk_pos hu0 hu1 hX k).le (Hq_pos _).le) (yy_pos hp hp1 hθ hz hP _).le
    have h1 : Hq X * ∑ j ∈ Ico a b, kap p θ z P i j / D * A j ≤ ∑ κ ∈ range b, q κ * Mk θ⁻¹ X κ := by
      rw [hswap]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (Hq_pos X).le
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (hkap0 j) hS hD) (hA0 j hj)
    have h2 : ∑ κ ∈ range b, q κ / Zg η L * ((1 - 3 * ε / 8) * Mk θ⁻¹ X κ)
        = (1 - 3 * ε / 8) / Zg η L * ∑ κ ∈ range b, q κ * Mk θ⁻¹ X κ := by
      rw [mul_sum]; exact sum_congr rfl fun κ _ => by ring
    have h3 : Real.exp (-ε) ≤ (1 - 3 * ε / 8) / Zg η L := by
      rw [le_div_iff₀ hZ]
      calc _ ≤ (1 - ε / 2) * (1 + ε / 8) := mul_le_mul hexpε hZ1 hZ.le (by linarith)
        _ ≤ _ := by nlinarith
    rw [h2]
    calc _ = Real.exp (-ε) * (Hq X * ∑ j ∈ Ico a b, kap p θ z P i j / D * A j) := by ring
      _ ≤ Real.exp (-ε) * ∑ κ ∈ range b, q κ * Mk θ⁻¹ X κ := by gcongr
      _ ≤ _ := by gcongr

end
end Lower
#print axioms Lower.cross
