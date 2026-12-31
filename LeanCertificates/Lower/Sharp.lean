import LeanCertificates.Lower.Setup

/-! # The timer law for every `β < 0.66783`, and the lower bound for every `q > 100000/66783` -/

open Finset

namespace Lower

local notation "p₀" => (66783 / 100000 : ℝ)

open Lower.Fix in
set_option maxHeartbeats 4000000 in
/-- **The timer law below `0.66783`.** -/
theorem timerLaw_sharp {β : ℝ} (hβ0 : 0 < β) (hβ : β < p₀) : TimerLaw β := by
  refine timerLaw_of_ratio fun ε hε => ?_
  have hp : 0 < p₀ := by norm_num
  have hp2 : p₀ < 1 := by norm_num
  obtain ⟨ρ, C, θ, z, D, ε₃, V, W, n, mm, hρ0, hC0, hK, st⟩ := exists_setup hβ (show 0 < ε / 4 by positivity)
  obtain ⟨hθ, hθ2, hz, hzW, hnW, hD1, hD, hV1, hε30, hε31, e1, hnV, hmm, K, hgain⟩ := st
  have hθ0 : 0 < θ := by linarith
  have hP : 0 < 2 * W + 1 := by omega
  have hY := Yl_law hp hp2 hθ hz hP
  set z₀ : ℕ → ℝ := fun j => vr θ n j / 2 with hz₀
  have hz0 : ∀ j ∈ range (2 * n + 1), 0 < z₀ j := fun j _ => half_pos (vr_pos hθ0 n j)
  -- remove the constant with a prefix
  obtain ⟨pre, hpre, hb⟩ := exists_prefix (TT θ z D ε₃ ρ W n mm) z₀ (fun x => ∑ j ∈ range (2 * n + 1), uu θ n j * x j)
    (ss ρ (1 / 200000) C) (fun t => 0 ≤ t ∧ t ≤ 1) hgain (show 0 < ε / (8 * 200000) by positivity)
  obtain ⟨w, hw0, hw⟩ := pull_act (ε := ε₃) (ρ := ρ) (W := W) (mm := mm) (u := uu θ n) hθ hz hD1 pre
    (fun j _ => uu_pos hθ n j)
  replace hb : ∀ b : List ℝ, (∀ t ∈ b, 0 ≤ t ∧ t ≤ 1) → (b.map (ss ρ (1 / 200000) C)).sum - ε / (8 * 200000)
      ≤ ∑ j ∈ range (2 * n + 1), w j * act (TT θ z D ε₃ ρ W n mm) b z₀ j - ∑ j ∈ range (2 * n + 1), w j * z₀ j := by
    intro b hb'
    rw [← hw, ← hw]; exact hb b hb'
  clear hgain hw
  set Z := ∑ j ∈ range (2 * n + 1), w j * z₀ j with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun j hj => (mul_pos (hw0 j hj) (hz0 j hj)).le
  obtain ⟨ε₄, hε40, hε41, hε42, hε43⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ ε / 8 ∧ 200000 * (2 * e * Z) ≤ ε / 8 := by
    refine ⟨min (1 / 2) (min (ε / 8) (ε / (8 * 200000 * 2 * (Z + 1)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc _ ≤ 200000 * (2 * (ε / (8 * 200000 * 2 * (Z + 1))) * (Z + 1)) := by
          gcongr
          · exact (min_le_right _ _).trans (min_le_right _ _)
          · linarith
      _ = _ := by field_simp
  obtain ⟨μ, hμ0, hμ⟩ := exists_low ((List.range (2 * W + 1)).flatMap fun i =>
      (List.range (2 * W + 1)).map fun k => Mk θ⁻¹ (Xg θ z i) k) (by
    intro x hx
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact Mk_pos (by positivity) (inv_lt_one_of_one_lt₀ hθ) (Xg_pos hθ hz i) k)
  have hμ' : ∀ i < 2 * W + 1, ∀ k < 2 * W + 1, μ ≤ Mk θ⁻¹ (Xg θ z i) k := fun i hi k hk =>
    hμ _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩)
  set Λ := 2 * V + 4 / ε₄ with hΛdef
  have hΛV : 2 * V ≤ Λ := by have : 0 < 4 / ε₄ := by positivity
                             linarith
  have hΛ1 : V + 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ4 : 2 / (Λ - V) ≤ ε₄ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : ε₄ / 2 * (4 / ε₄) = 2 := by field_simp; norm_num
    nlinarith [mul_pos hε40 (by linarith : 0 < V)]
  clear_value Λ
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ d : ℝ, 0 < d ∧ V * d ≤ ε₄ / 4 ∧ V ^ 3 * d ≤ ε₃ / 16 * μ := by
    refine ⟨min (ε₄ / 4 / V) (ε₃ / 16 * μ / V ^ 3), by positivity, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact min_le_left _ _
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨η, L, hη, hL, hηL, hη1, hη2, hη3⟩ : ∃ (η : ℝ) (L : ℕ), 0 < η ∧ 0 < L ∧ η * L = Λ ∧
      η * (18 * Λ ^ 3) ≤ ε₄ / 4 ∧ η * (18 * Λ ^ 3) ≤ ε₃ / 8 ∧ η * (18 * V ^ 2 * Λ ^ 3) ≤ ε₃ / 16 * μ := by
    set e := min (ε₄ / 4 / (18 * Λ ^ 3)) (min (ε₃ / 8 / (18 * Λ ^ 3)) (ε₃ / 16 * μ / (18 * V ^ 2 * Λ ^ 3)))
      with he
    have he0 : 0 < e := by positivity
    obtain ⟨L, hL⟩ := exists_nat_gt (Λ / e)
    have hL0 : (0 : ℝ) < L := lt_trans (by positivity) hL
    have hle : Λ / L ≤ e := by
      rw [div_le_iff₀ hL0]; rw [div_lt_iff₀ he0] at hL; linarith
    refine ⟨Λ / L, L, by positivity, by exact_mod_cast hL0, by field_simp, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ (by positivity)]; exact hle.trans (min_le_left _ _)
    · rw [← le_div_iff₀ (by positivity)]
      exact hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← le_div_iff₀ (by positivity)]
      exact hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hvV : ∀ j ∈ range (2 * n + 1), θ * vr θ n j ≤ V := by
    intro j hj
    refine le_trans ?_ hnV
    have h1 : vr θ n j ≤ θ ^ n := by
      unfold vr
      rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hθ.le (by have := mem_range.1 hj; omega)
    rw [pow_succ, mul_comm]; gcongr
  -- terminal values
  let a₀ : ℕ → ℝ := fun j => (1 - ε₄) * z₀ j
  have ha₀ : ∀ j ∈ range (2 * n + 1), 0 < a₀ j := fun j hj => mul_pos (by linarith) (hz0 j hj)
  have hbase : ∀ k, Bd (Yl p₀ θ z (2 * W + 1)) η L δ θ n (k + 1) [] a₀ := by
    intro k j hj v s hv1 hv2 hs hs1
    have hv := lt_of_lt_of_le (vr_pos hθ0 n j) hv1
    refine le_trans ?_ (terminal_ge (Yl p₀ θ z (2 * W + 1)) (Λ := Λ) hη hηL hV1 hv
      (hv2.trans (hvV j hj)) hs (by simpa using hs1) hδ (by linarith) hΛ1 (k + 1))
    simp only [a₀, hz₀]; rw [mul_comm]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hact := bd_act (Y := Yl p₀ θ z (2 * W + 1)) (ε := ε₃) (ρ := ρ) (mm := mm) hθ hz hD1 ha₀ hbase
    (fun t h1 h2 h hh a ha k hk => by
      obtain ⟨m1, m2, m3⟩ := hmm t h1 h2
      exact bd_large hθ hθ2 hz hzW hnW hD hη hδ hηL hV1 hΛV hε30 hε31 e1 hη2 (by linarith) hμ' hnV m1 m2 m3 h2 hh ha k hk)
    (fun t h1 h hh a ha k hk => bd_small hY hθ hη hL hδ h1 hh ha k hk)
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((ρ ^ β)⁻¹)
  -- the initial ramps
  refine ⟨ratios (Yl p₀ θ z (2 * W + 1)) η L, (List.range (2 * n + 1)).flatMap fun j =>
    (List.range L).map fun i => (200000 * w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))),
      zeta η i / vr θ n j), δ, K₀ + 1, law_ratios hY hη hL, hδ, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    have h1 := vr_pos hθ0 n j
    have h2 := zeta_pos hη i
    have h3 := hw0 j (mem_range.2 (List.mem_range.1 hj))
    exact ⟨by positivity, by positivity⟩
  intro h h0 hh
  have hle1 : ∀ t ∈ h, t ≤ 1 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have h1 : t ^ β ≤ (h.map fun t => t ^ β).sum := List.single_le_sum (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact Real.rpow_nonneg (h0 y hy) _) _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    have h2 := Real.one_lt_rpow hcon hβ0
    linarith
  have hsum1 : h.sum ≤ 1 := by
    have : (h.map fun t => t).sum ≤ (h.map fun t => t ^ β).sum := sum_map_le h fun t ht => by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ β := by
          rcases (h0 t ht).eq_or_lt with h1 | h1
          · rw [← h1, Real.rpow_one]; exact Real.rpow_nonneg le_rfl _
          · exact Real.rpow_le_rpow_of_exponent_ge h1 (hle1 t ht) (by linarith)
    rw [List.map_id'] at this
    linarith
  have hcnt : nbig ρ h ≤ K₀ := by
    have h1 := (nbig_le (β := β) hρ0 hβ0 h h0).trans hh
    have h2 : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ0 _
    have h3 : (nbig ρ h : ℝ) ≤ (ρ ^ β)⁻¹ := by rw [← one_div, le_div_iff₀ h2]; exact h1
    exact_mod_cast h3.trans hK₀
  have hbd := hact h h0 hle1 K₀ hcnt
  set y := act (TT θ z D ε₃ ρ W n mm) h z₀ with hy
  have hbd' : ∀ j ∈ range (2 * n + 1), ∀ v s, vr θ n j ≤ v → v ≤ θ * vr θ n j → 0 ≤ s → s + h.sum ≤ 1 →
      (1 - ε₄) * y j ≤ Gv (Yl p₀ θ z (2 * W + 1)) η L δ (K₀ + 1) v s h := by
    have : act (TT θ z D ε₃ ρ W n mm) h a₀ = fun j => (1 - ε₄) * y j := act_smul h _ _
    rw [this] at hbd; exact hbd
  -- the value of the initial ramps
  have hval : ∀ j ∈ range (2 * n + 1), 200000 * w j * ((1 - ε₄) * y j - z₀ j * (1 + ε₄))
      ≤ ∑ i ∈ range L, 200000 * w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i)))
        * (Qv (ratios (Yl p₀ θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h - zeta η i / vr θ n j) := by
    intro j hj
    have hv := vr_pos hθ0 n j
    have hwj := hw0 j hj
    have h1 := hbd' j hj (vr θ n j) 0 le_rfl (by nlinarith) le_rfl (by linarith)
    have h2 : Gv (Yl p₀ θ z (2 * W + 1)) η L δ (K₀ + 1) (vr θ n j) 0 h
        ≤ ∑ i ∈ range L, η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))
          * Qv (ratios (Yl p₀ θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_zero, sub_zero, sub_zero]
      split_ifs
      · exact le_rfl
      · have := Qv_nonneg (law_ratios hY hη hL) hδ.le h (K₀ + 1) (zeta η i / vr θ n j)
          (div_nonneg (zeta_pos hη i).le hv.le) h0
        positivity
    have h3 := initial_le hη (by linarith) hηL hv
    have h4 : vr θ n j / 2 * (1 + η * (18 * Λ ^ 3)) ≤ vr θ n j / 2 * (1 + ε₄) := by gcongr; linarith
    calc _ ≤ 200000 * w j * (∑ i ∈ range L, η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))
          * Qv (ratios (Yl p₀ θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h
          - ∑ i ∈ range L, η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i)) * (zeta η i / vr θ n j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [hz₀]; linarith
      _ = _ := by
          rw [← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have htot : ((((List.range (2 * n + 1)).flatMap fun j => (List.range L).map fun i =>
      ((200000 * w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))), zeta η i / vr θ n j) : ℝ × ℝ))).map
        fun u => u.1 * (Qv (ratios (Yl p₀ θ z (2 * W + 1)) η L) δ (K₀ + 1) u.2 h - u.2)).sum
      = ∑ j ∈ range (2 * n + 1), ∑ i ∈ range L, 200000 * w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i)))
        * (Qv (ratios (Yl p₀ θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h - zeta η i / vr θ n j) := by
    rw [sum_flatMap, list_range_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_map, list_range_sum]; rfl
  rw [htot]
  refine le_trans ?_ (sum_le_sum hval)
  have e2 : ∑ j ∈ range (2 * n + 1), 200000 * w j * ((1 - ε₄) * y j - z₀ j * (1 + ε₄))
      = 200000 * ((1 - ε₄) * (∑ j ∈ range (2 * n + 1), w j * y j - Z)) - 200000 * (2 * ε₄ * Z) := by
    rw [hZ, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e2]
  have hpot := hb h fun t ht => ⟨h0 t ht, hle1 t ht⟩
  -- the gain dominates the length
  have hpt : ∀ t ∈ h, t - (1 + 200000 * C) * ρ ^ (1 - β) * t ^ β ≤ 200000 * ss ρ (1 / 200000) C t := by
    intro t ht
    have ht0 := h0 t ht
    have htb : 0 ≤ t ^ β := Real.rpow_nonneg ht0 _
    have hρb : 0 ≤ ρ ^ (1 - β) := Real.rpow_nonneg hρ0.le _
    unfold ss
    split_ifs with h1
    · have h2 : 0 < t := lt_of_lt_of_le hρ0 h1
      have h3 : t ≤ t ^ p₀ := by
        calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ p₀ := Real.rpow_le_rpow_of_exponent_ge h2 (hle1 t ht) hp2.le
      have h5 : 0 ≤ (1 + 200000 * C) * ρ ^ (1 - β) * t ^ β := by positivity
      linarith
    · push Not at h1
      have h2 : t ≤ ρ ^ (1 - β) * t ^ β := by
        rcases ht0.eq_or_lt with h3 | h3
        · rw [← h3]; exact mul_nonneg hρb (Real.rpow_nonneg le_rfl _)
        · calc t = t ^ (1 - β) * t ^ β := by rw [← Real.rpow_add h3]; simp
            _ ≤ _ := by gcongr; linarith
      have h5 : (1 + 200000 * C) * t ≤ (1 + 200000 * C) * (ρ ^ (1 - β) * t ^ β) := by gcongr
      linarith
  have hsum := sum_map_le h hpt
  rw [sum_map_sub', List.sum_map_mul_left, List.sum_map_mul_left, List.map_id'] at hsum
  have hfin : (1 + 200000 * C) * ρ ^ (1 - β) * (h.map fun t => t ^ β).sum ≤ ε / 4 := by
    have : 0 ≤ ρ ^ (1 - β) := Real.rpow_nonneg hρ0.le _
    calc _ ≤ (1 + 200000 * C) * ρ ^ (1 - β) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact hK
  have hX : h.sum - 3 * ε / 8 ≤ 200000 * (∑ j ∈ range (2 * n + 1), w j * y j - Z) := by
    have : 200000 * (ε / (8 * 200000)) = ε / 8 := by field_simp
    have hsum' : h.sum - (1 + 200000 * C) * ρ ^ (1 - β) * (h.map fun t => t ^ β).sum
      ≤ 200000 * (h.map (ss ρ (1 / 200000) C)).sum := hsum
    linarith
  have hY1 := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ 1 - ε₄)
  have hY2 : ε₄ * h.sum ≤ ε₄ * 1 := by gcongr
  have hY3 : 0 ≤ ε₄ * (3 * ε / 8) := by positivity
  linarith

/-- **Unconditional lower bound**: every exponent `q > 100000/66783 ≈ 1.49739`. For all large `T` there is
a convex function with 1-Lipschitz gradient on which every list of `T` nonnegative steps has error at
least `T^(-q)`. -/
theorem lower_bound_sharp (q : ℝ) (hq : 100000 / 66783 < q) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x xs : EuclideanSpace ℝ (Fin d)), SmoothConvex f xs ∧ ‖x - xs‖ ≤ 1 ∧
        ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) →
          (T : ℝ) ^ (-q) ≤ f (GD.run (gradient f) x h) - f xs :=
  lower_bound_of_timerLaw_above (fun β h1 h2 => timerLaw_sharp (by linarith) h2) q hq

end Lower

#print axioms Lower.timerLaw_sharp
#print axioms Lower.lower_bound_sharp
#print axioms Lower.three_halves
