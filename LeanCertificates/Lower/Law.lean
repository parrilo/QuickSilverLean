import LeanCertificates.Lower.Large
import LeanCertificates.Lower.Main

/-! # The timer law for every `β < 2/3`, and exponents arbitrarily close to `3/2` -/

open Finset

namespace Lower

/-- Number of steps of length at least `ρ`. -/
noncomputable def nbig (ρ : ℝ) (h : List ℝ) : ℕ := (h.map fun t => if ρ ≤ t then 1 else 0).sum

theorem nbig_le {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (h : List ℝ) (h0 : ∀ t ∈ h, 0 ≤ t) :
    (nbig ρ h : ℝ) * ρ ^ β ≤ (h.map fun t => t ^ β).sum := by
  induction h with
  | nil => simp [nbig]
  | cons t h ih =>
    have ih := ih fun x hx => h0 x (by simp [hx])
    have ht := h0 t (by simp)
    unfold nbig at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    push_cast
    split_ifs with h1
    · have : ρ ^ β ≤ t ^ β := Real.rpow_le_rpow hρ.le h1 hβ.le
      push_cast at ih ⊢; linarith
    · have : 0 ≤ t ^ β := Real.rpow_nonneg ht _
      push_cast at ih ⊢; linarith

/-- Induction over the schedule, last step first. -/
theorem induct {Y : List (ℝ × ℝ)} {p θ η δ ρ g C : ℝ} {n L : ℕ} {a₀ : ℕ → ℝ}
    (ha₀ : ∀ j ∈ range (2 * n + 1), 0 < a₀ j) (hbase : ∀ k, Bd Y η L δ θ n (k + 1) [] a₀)
    (large : ∀ t, ρ ≤ t → t ≤ 1 → ∀ h : List ℝ, (∀ x ∈ h, 0 ≤ x) → ∀ a : ℕ → ℝ,
      (∀ j ∈ range (2 * n + 1), 0 < a j) → ∃ a' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a' j) ∧
        (∀ k, Bd Y η L δ θ n k h a → Bd Y η L δ θ n (k + 1) (t :: h) a') ∧
        EE p θ n a + g * t ^ p ≤ EE p θ n a')
    (small : ∀ t, 0 ≤ t → ∀ h : List ℝ, (∀ x ∈ h, 0 ≤ x) → ∀ a : ℕ → ℝ,
      (∀ j ∈ range (2 * n + 1), 0 < a j) → ∃ a' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a' j) ∧
        (∀ k, Bd Y η L δ θ n (k + 1) h a → Bd Y η L δ θ n (k + 1) (t :: h) a') ∧
        EE p θ n a - C * t ≤ EE p θ n a') (h : List ℝ) :
    (∀ t ∈ h, 0 ≤ t) → (∀ t ∈ h, t ≤ 1) → ∃ a : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a j) ∧
      (∀ k, nbig ρ h ≤ k → Bd Y η L δ θ n (k + 1) h a) ∧
      EE p θ n a₀ + (h.map fun t => if ρ ≤ t then g * t ^ p else -(C * t)).sum ≤ EE p θ n a := by
  induction h with
  | nil => intro _ _; exact ⟨a₀, ha₀, fun k _ => hbase k, by simp⟩
  | cons t h ih =>
    intro h0 h1
    have h0' : ∀ x ∈ h, 0 ≤ x := fun x hx => h0 x (by simp [hx])
    obtain ⟨a, a1, a2, a3⟩ := ih h0' fun x hx => h1 x (by simp [hx])
    have ec : nbig ρ (t :: h) = (if ρ ≤ t then 1 else 0) + nbig ρ h := by simp [nbig]
    by_cases ht : ρ ≤ t
    · obtain ⟨a', b1, b2, b3⟩ := large t ht (h1 t (by simp)) h h0' a a1
      refine ⟨a', b1, fun k hk => ?_, ?_⟩
      · rw [ec, ite_eq_left ht] at hk
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact b2 _ (a2 k (by omega))
      · simp only [List.map_cons, List.sum_cons, ht, ite_true]; linarith
    · obtain ⟨a', b1, b2, b3⟩ := small t (h0 t (by simp)) h h0' a a1
      refine ⟨a', b1, fun k hk => ?_, ?_⟩
      · rw [ec, ite_eq_right ht, zero_add] at hk
        exact b2 _ (a2 k hk)
      · simp only [List.map_cons, List.sum_cons, ht, ite_false]; linarith

/-- Geometric sum of the rates. -/
theorem rate_sum {θ q R : ℝ} {n : ℕ} (hθ : 1 < θ) (hθ2 : θ ≤ 2) (hq : 0 < q) (hq1 : q ≤ 1)
    (hR : 1 ≤ R) (hn : θ ^ n ≤ 2 * R) :
    Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ q ≤ 4 * R ^ q / q := by
  have h0 : 0 < θ := by linarith
  have hl : 0 < Real.log θ := Real.log_pos hθ
  have h1 : Real.log θ * q ≤ θ ^ q - 1 := by
    have := Real.add_one_le_exp (Real.log θ * q)
    rw [Real.rpow_def_of_pos h0]; linarith
  have h2 : ∀ N, (θ ^ q - 1) * ∑ j ∈ range N, vr θ n j ^ q ≤ vr θ n N ^ q := by
    intro N
    induction N with
    | zero => simp; exact Real.rpow_nonneg (vr_pos h0 n 0).le _
    | succ N ih =>
      have e : vr θ n (N + 1) ^ q = θ ^ q * vr θ n N ^ q := by
        rw [← Real.mul_rpow h0.le (vr_pos h0 n N).le]; congr 1; unfold vr; ring
      rw [sum_range_succ, mul_add, e]; linarith
  have h3 : vr θ n (2 * n + 1) ^ q ≤ 4 * R ^ q := by
    have e : vr θ n (2 * n + 1) = θ ^ n * θ := by unfold vr; field_simp; ring
    calc _ ≤ (4 * R) ^ q := by
          refine Real.rpow_le_rpow (vr_pos h0 _ _).le ?_ hq.le
          rw [e]; nlinarith [pow_pos h0 n]
      _ = 4 ^ q * R ^ q := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 4 * R ^ q := by
          have : (4 : ℝ) ^ q ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
          rw [Real.rpow_one] at this; gcongr
  have h4 : 0 ≤ ∑ j ∈ range (2 * n + 1), vr θ n j ^ q :=
    sum_nonneg fun j _ => Real.rpow_nonneg (vr_pos h0 n j).le _
  rw [le_div_iff₀ hq]
  calc _ = Real.log θ * q * ∑ j ∈ range (2 * n + 1), vr θ n j ^ q := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h1 h4).trans ((h2 _).trans h3)

set_option maxHeartbeats 4000000 in
/-- **The timer law below `2/3`.** -/
theorem timerLaw_three_halves {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 2 / 3) : TimerLaw β := by
  refine timerLaw_of_ratio fun ε hε => ?_
  -- exponents and the gain
  set p := (β + 2 / 3) / 2 with hpdef
  have hp : 0 < p := by rw [hpdef]; linarith
  have hp1 : p < 2 / 3 := by rw [hpdef]; linarith
  have hp2 : p < 1 := by linarith
  have hβp : β < p := by rw [hpdef]; linarith
  clear_value p
  have hI := Ig_pos hp hp1
  set I := Ig p with hIdef
  obtain ⟨τ, hτ, hτ1, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 4 * τ / (1 / 4 ^ 16) * (4 / p) ≤ I / 4 := by
    refine ⟨min 1 (I * p / (64 * 4 ^ 16)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 4 * (I * p / (64 * 4 ^ 16)) / (1 / 4 ^ 16) * (4 / p) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  clear_value I
  obtain ⟨S, hS0, hS⟩ := gain_window hp hp2 (by positivity : 0 < I / 4)
  rw [← hIdef] at hS
  obtain ⟨B, hB1, hB⟩ := restart_window hp hp2 hτ hτ1
  set M := max B (Real.exp S) with hM
  have hMB : B ≤ M := le_max_left _ _
  have hMS : Real.exp S ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := hB1.trans hMB
  clear_value M
  -- the largest rate
  set C₃ := (1 + 16 / I * (8 / (1 - p))) * (2 * M) ^ (1 - β) with hC₃
  have h1p : 0 < 1 - p := by linarith
  have hC₃0 : 0 < C₃ := by positivity
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, 2 * M ≤ R ∧ C₃ * R ^ (-(p - β)) ≤ ε / 2 := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < p - β)).const_mul C₃
    rw [mul_zero] at h1
    exact ((Filter.eventually_ge_atTop (2 * M)).and
      (h1.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))).exists
  have hR0 : 1 ≤ R := by linarith
  set ρ := 2 * M / R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hK : (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * ρ ^ (1 - β) ≤ ε / 2 := by
    refine le_trans ?_ hR2
    have a1 : 1 ≤ R ^ (1 - p) := Real.one_le_rpow hR0 h1p.le
    have a2 : ρ ^ (1 - β) = (2 * M) ^ (1 - β) * R ^ (-(1 - β)) := by
      rw [hρ, Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith)]; rfl
    have a3 : R ^ (-(p - β)) = R ^ (1 - p) * R ^ (-(1 - β)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [a2, a3, hC₃]
    have a4 : 1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))
        ≤ (1 + 16 / I * (8 / (1 - p))) * R ^ (1 - p) := by
      have : 16 / I * (8 * R ^ (1 - p) / (1 - p)) = 16 / I * (8 / (1 - p)) * R ^ (1 - p) := by ring
      rw [this]; linarith
    calc _ ≤ (1 + 16 / I * (8 / (1 - p))) * R ^ (1 - p) * ((2 * M) ^ (1 - β) * R ^ (-(1 - β))) := by
          gcongr
      _ = _ := by ring
  -- the mesh
  obtain ⟨ε₃, hε30, hε31, hε32⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e * ((4 * R + 1) * (2 * R)) ≤ ρ ^ p * (I / 16) := by
    have : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ0 _
    refine ⟨min 1 (ρ ^ p * (I / 16) / ((4 * R + 1) * (2 * R))), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨l₀, hl00, hl₀⟩ := riem_gain p (4 * R + 1) (by positivity : 0 < I / 4 / (4 * R + 1))
  obtain ⟨θ, hθ, hθ2, hθ3, hθ4⟩ : ∃ θ : ℝ, 1 < θ ∧ θ ≤ 2 ∧ 3 * (4 * R) * (θ - 1) ≤ ε₃ / 4 ∧
      Real.log θ ≤ l₀ := by
    have h1 : 0 < min 1 (min (ε₃ / (48 * R)) l₀) := by positivity
    refine ⟨1 + min 1 (min (ε₃ / (48 * R)) l₀), by linarith, by linarith [min_le_left 1 (min (ε₃ / (48 * R)) l₀)], ?_, ?_⟩
    · have : min 1 (min (ε₃ / (48 * R)) l₀) ≤ ε₃ / (48 * R) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this
      rw [add_sub_cancel_left]; linarith
    · have : min 1 (min (ε₃ / (48 * R)) l₀) ≤ l₀ := (min_le_right _ _).trans (min_le_right _ _)
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + min 1 (min (ε₃ / (48 * R)) l₀))
      linarith
  have hθ0 : 0 < θ := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_near hθ hθ2 hR0
  set l := Real.log θ with hl
  have hl0 : 0 < l := Real.log_pos hθ
  have hpow : ∀ k : ℕ, Real.exp (l * k) = θ ^ k := fun k => by
    rw [mul_comm, Real.exp_natCast_mul, hl, Real.exp_log hθ0]
  have hln : l * n ≤ 2 * R := by
    have h1 := Real.add_one_le_exp (l * n)
    rw [hpow] at h1; linarith
  have hl1 : l ≤ 1 := by have := Real.log_le_sub_one_of_pos hθ0; linarith
  obtain ⟨W, z, D, hW, hz, hzW, hD1, hD, hwin⟩ := hB θ hθ hθ2 (2 * n)
  have hP : 0 < 2 * W + 1 := by omega
  have hY := Yl_law hp hp2 hθ hz hP
  -- the atoms
  have hEN0 : 0 ≤ EN p θ n := mul_nonneg hl0.le (sum_nonneg fun j _ => Real.rpow_nonneg (vr_pos hθ0 n j).le _)
  have hENb : EN p θ n ≤ (4 * R + 1) * (2 * R) := by
    have h1 : ∀ j ∈ range (2 * n + 1), vr θ n j ^ (-p) ≤ 2 * R := by
      intro j _
      have h2 : (θ ^ n)⁻¹ ≤ vr θ n j := by
        unfold vr; rw [← one_div]; gcongr; exact one_le_pow₀ hθ.le
      calc _ ≤ (θ ^ n)⁻¹ ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
        _ = (θ ^ n) ^ p := by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        _ ≤ (θ ^ n) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hθ.le) hp2.le
        _ ≤ _ := by rw [Real.rpow_one]; exact hn2
    have h2 := sum_le_sum h1
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    push_cast at h2
    calc EN p θ n ≤ l * ((2 * n + 1) * (2 * R)) := mul_le_mul_of_nonneg_left h2 hl0.le
      _ = (2 * (l * n) + l) * (2 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨ε₄, hε40, hε41, hε42⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ 16 / I * (3 * e * EN p θ n) ≤ ε / 2 := by
    refine ⟨min (1 / 2) (ε * I / (96 * (EN p θ n + 1))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 16 / I * (3 * (ε * I / (96 * (EN p θ n + 1))) * (EN p θ n + 1)) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = _ := by field_simp; norm_num
  obtain ⟨μ, hμ0, hμ⟩ := exists_low ((List.range (2 * W + 1)).flatMap fun i =>
      (List.range (2 * W + 1)).map fun k => Mk θ⁻¹ (Xg θ z i) k) (by
    intro x hx
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact Mk_pos (by positivity) (inv_lt_one_of_one_lt₀ hθ) (Xg_pos hθ hz i) k)
  have hμ' : ∀ i < 2 * W + 1, ∀ k < 2 * W + 1, μ ≤ Mk θ⁻¹ (Xg θ z i) k := fun i hi k hk =>
    hμ _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩)
  set V := 4 * R with hV
  have hV1 : 1 ≤ V := by linarith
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
  have hnV : θ ^ (n + 1) ≤ V := by rw [pow_succ]; nlinarith [pow_pos hθ0 n]
  have hvV : ∀ j ∈ range (2 * n + 1), θ * vr θ n j ≤ V := by
    intro j hj
    refine le_trans ?_ hnV
    have h1 : vr θ n j ≤ θ ^ n := by
      unfold vr
      rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hθ.le (by have := mem_range.1 hj; omega)
    rw [pow_succ, mul_comm]; gcongr
  -- terminal values
  let a₀ : ℕ → ℝ := fun j => vr θ n j / 2 * (1 - ε₄)
  have ha₀ : ∀ j ∈ range (2 * n + 1), 0 < a₀ j := fun j _ =>
    mul_pos (half_pos (vr_pos hθ0 n j)) (by linarith)
  have hbase : ∀ k, Bd (Yl p θ z (2 * W + 1)) η L δ θ n (k + 1) [] a₀ := by
    intro k j hj v s hv1 hv2 hs hs1
    have hv := lt_of_lt_of_le (vr_pos hθ0 n j) hv1
    refine le_trans ?_ (terminal_ge (Yl p θ z (2 * W + 1)) (Λ := Λ) hη hηL hV1 hv
      (hv2.trans (hvV j hj)) hs (by simpa using hs1) hδ (by linarith) hΛ1 (k + 1))
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  -- large steps
  have hlarge : ∀ t, ρ ≤ t → t ≤ 1 → ∀ h : List ℝ, (∀ x ∈ h, 0 ≤ x) → ∀ a : ℕ → ℝ,
      (∀ j ∈ range (2 * n + 1), 0 < a j) → ∃ a' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a' j) ∧
        (∀ k, Bd (Yl p θ z (2 * W + 1)) η L δ θ n k h a →
          Bd (Yl p θ z (2 * W + 1)) η L δ θ n (k + 1) (t :: h) a') ∧
        EE p θ n a + I / 16 * t ^ p ≤ EE p θ n a' := by
    intro t ht ht1 h hh a ha
    have ht0 : 0 < t := lt_of_lt_of_le hρ0 ht
    obtain ⟨m₀, hm1, hm2⟩ := exists_nat_pow_near (x := 1 / t) (by rw [le_div_iff₀ ht0]; linarith) hθ
    set m := m₀ + 1 with hm
    have hθm : 0 < θ ^ m := by positivity
    have b1 : (θ ^ m)⁻¹ ≤ t := by
      rw [← one_div, div_le_iff₀ hθm]; rw [div_lt_iff₀ ht0] at hm2; linarith
    have b2 : t ≤ θ * (θ ^ m)⁻¹ := by
      have e : θ * (θ ^ m)⁻¹ = (θ ^ m₀)⁻¹ := by rw [hm, pow_succ]; field_simp
      rw [e, ← one_div, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ ht0] at hm1; linarith
    have b3 : θ ^ m * M ≤ R := by
      have h1 : θ ^ m * t ≤ 2 := by
        rw [le_div_iff₀ ht0] at hm1
        rw [hm, pow_succ]; nlinarith
      have h2 : θ ^ m * ρ ≤ 2 := (mul_le_mul_of_nonneg_left ht hθm.le).trans h1
      have h3 : θ ^ m * ρ = θ ^ m * M * 2 / R := by rw [hρ]; ring
      rw [h3, div_le_iff₀ (by linarith)] at h2; linarith
    have b4 : m ≤ n := by
      refine (pow_le_pow_iff_right₀ hθ).1 (le_trans ?_ hn1)
      nlinarith
    have b5 : M ≤ θ ^ (n - m) := by
      have h1 : θ ^ (n - m) * θ ^ m = θ ^ n := by rw [← pow_add]; congr 1; omega
      have h2 : M * θ ^ m ≤ θ ^ (n - m) * θ ^ m := by rw [h1]; linarith
      exact le_of_mul_le_mul_right h2 hθm
    have b6 : M ≤ θ ^ (n + m) := b5.trans (pow_le_pow_right₀ hθ.le (by omega))
    have b7 : M ≤ θ ^ (n - m + 1) := b5.trans (pow_le_pow_right₀ hθ.le (by omega))
    have hSl : ∀ k : ℕ, M ≤ θ ^ k → S ≤ l * k := fun k hk => by
      rw [← hpow] at hk; exact Real.exp_le_exp.1 (hMS.trans hk)
    have c1 := hSl _ b6
    have c2 := hSl _ b7
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast b4
    have hlm : l * m ≤ l * n := by gcongr
    push_cast [Nat.cast_sub b4] at c1 c2
    have hsum := hl₀ l (-(l * (n + m))) (2 * n + 1) hl0 hθ4 (by linarith) (by push_cast; linarith)
    have hint := (abs_le.1 (hS (-(l * (n + m))) (-(l * (n + m)) + l * ((2 * n + 1 : ℕ) : ℝ))
      (by linarith) (by push_cast; linarith))).1
    have hG : I / 2 ≤ ∑ j ∈ range (2 * n + 1), l * gg p (-(l * (n + m)) + l * j) := by
      refine le_trans ?_ hsum
      have h1 : l * ((2 * n + 1 : ℕ) : ℝ) ≤ 4 * R + 1 := by push_cast; linarith
      have h2 : I / 4 / (4 * R + 1) * (l * ((2 * n + 1 : ℕ) : ℝ)) ≤ I / 4 := by
        calc _ ≤ I / 4 / (4 * R + 1) * (4 * R + 1) := by gcongr
          _ = _ := by field_simp
      linarith
    obtain ⟨a', d1, d2, d3⟩ := large_step (V := V) (μ := μ) (h₀ := t) hp hp2 hθ hθ2 hz hzW hW hD1 hD
      hwin (by positivity) hτ hτ1 hη hδ hηL hV1 hΛV hε30 hε31 hθ3 hη2 (by linarith) hμ' hnV b4 b1 b2
      ht1 (hMB.trans b6) (hMB.trans b7) hG hh ha
    refine ⟨a', d1, d2, le_trans ?_ d3⟩
    have f1 : t ^ p / 2 ≤ ((θ ^ m)⁻¹) ^ p := by
      have h1 : t / 2 ≤ (θ ^ m)⁻¹ := by
        have : 0 < (θ ^ m)⁻¹ := by positivity
        nlinarith
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 hp.le)
      rw [Real.div_rpow ht0.le (by norm_num)]
      have h2 : (2 : ℝ) ^ p ≤ 2 := by
        calc (2 : ℝ) ^ p ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
          _ = 2 := Real.rpow_one 2
      have := Real.rpow_nonneg ht0.le p
      gcongr
    have f2 : ρ ^ p ≤ t ^ p := Real.rpow_le_rpow hρ0.le ht hp.le
    have f3 : ε₃ * EN p θ n ≤ t ^ p * (I / 16) := by
      calc _ ≤ ε₃ * ((4 * R + 1) * (2 * R)) := by gcongr
        _ ≤ _ := hε32
        _ ≤ _ := by gcongr
    have f4 : t ^ p / 2 * (I / 4) ≤ ((θ ^ m)⁻¹) ^ p * (I / 2 - 4 * τ / (1 / 4 ^ 16) * (4 / p)) := by
      have := Real.rpow_nonneg (by positivity : 0 ≤ (θ ^ m)⁻¹) p
      exact mul_le_mul f1 (by linarith) (by positivity) this
    linarith
  -- small steps
  set C := θ * (l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p)) with hC
  have hCb : C ≤ 8 * R ^ (1 - p) / (1 - p) := by
    have h1 := rate_sum hθ hθ2 h1p (by linarith) hR0 hn2
    have h2 : 0 ≤ l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p) :=
      mul_nonneg hl0.le (sum_nonneg fun j _ => Real.rpow_nonneg (vr_pos hθ0 n j).le _)
    calc C ≤ 2 * (4 * R ^ (1 - p) / (1 - p)) := mul_le_mul hθ2 h1 h2 (by norm_num)
      _ = _ := by ring
  have hsmall : ∀ t, 0 ≤ t → ∀ h : List ℝ, (∀ x ∈ h, 0 ≤ x) → ∀ a : ℕ → ℝ,
      (∀ j ∈ range (2 * n + 1), 0 < a j) → ∃ a' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a' j) ∧
        (∀ k, Bd (Yl p θ z (2 * W + 1)) η L δ θ n (k + 1) h a →
          Bd (Yl p θ z (2 * W + 1)) η L δ θ n (k + 1) (t :: h) a') ∧
        EE p θ n a - C * t ≤ EE p θ n a' := by
    intro t ht h hh a ha
    obtain ⟨a', d1, d2, d3⟩ := small_step hY (p := p) hθ hη hL hδ ht hh ha
    exact ⟨a', d1, d2, by rw [← d3, hC]; linarith⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((ρ ^ β)⁻¹)
  -- the initial ramps
  let w : ℕ → ℝ := fun j => 16 / I * (l * vr θ n j ^ (-p) * (2 / vr θ n j))
  have hw0 : ∀ j, 0 < w j := fun j => by
    have h1 := vr_pos hθ0 n j
    have := Real.rpow_pos_of_pos h1 (-p)
    positivity
  refine ⟨ratios (Yl p θ z (2 * W + 1)) η L, (List.range (2 * n + 1)).flatMap fun j =>
    (List.range L).map fun i => (w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))),
      zeta η i / vr θ n j), δ, K₀ + 1, law_ratios hY hη hL, hδ, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, -, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    have h1 := vr_pos hθ0 n j
    have h2 := zeta_pos hη i
    have h3 := hw0 j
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
    have h2 := Real.one_lt_rpow hcon (by linarith : 0 < β)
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
  obtain ⟨a, a1, a2, a3⟩ := induct (C := C) ha₀ hbase hlarge hsmall h h0 hle1
  have hcnt : nbig ρ h ≤ K₀ := by
    have h1 := (nbig_le (β := β) hρ0 (by linarith) h h0).trans hh
    have h2 : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ0 _
    have h3 : (nbig ρ h : ℝ) ≤ (ρ ^ β)⁻¹ := by rw [← one_div, le_div_iff₀ h2]; exact h1
    exact_mod_cast h3.trans hK₀
  have hbd := a2 K₀ hcnt
  -- the value of the initial ramps
  have hval : ∀ j ∈ range (2 * n + 1), w j * (a j - vr θ n j / 2 * (1 + ε₄))
      ≤ ∑ i ∈ range L, w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i)))
        * (Qv (ratios (Yl p θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h - zeta η i / vr θ n j) := by
    intro j hj
    have hv := vr_pos hθ0 n j
    have h1 := hbd j hj (vr θ n j) 0 le_rfl (by nlinarith) le_rfl (by linarith)
    have h2 : Gv (Yl p θ z (2 * W + 1)) η L δ (K₀ + 1) (vr θ n j) 0 h
        ≤ ∑ i ∈ range L, η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))
          * Qv (ratios (Yl p θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_zero, sub_zero, sub_zero]
      split_ifs
      · exact le_rfl
      · have := Qv_nonneg (law_ratios hY hη hL) hδ.le h (K₀ + 1) (zeta η i / vr θ n j)
          (div_nonneg (zeta_pos hη i).le hv.le) h0
        positivity
    have h3 := initial_le hη (by linarith) hηL hv
    have h4 : vr θ n j / 2 * (1 + η * (18 * Λ ^ 3)) ≤ vr θ n j / 2 * (1 + ε₄) := by gcongr; linarith
    calc _ ≤ w j * (∑ i ∈ range L, η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))
          * Qv (ratios (Yl p θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h
          - ∑ i ∈ range L, η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i)) * (zeta η i / vr θ n j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hw0 j).le
          linarith
      _ = _ := by
          rw [← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have htot : ((((List.range (2 * n + 1)).flatMap fun j => (List.range L).map fun i =>
      ((w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i))), zeta η i / vr θ n j) : ℝ × ℝ))).map
        fun u => u.1 * (Qv (ratios (Yl p θ z (2 * W + 1)) η L) δ (K₀ + 1) u.2 h - u.2)).sum
      = ∑ j ∈ range (2 * n + 1), ∑ i ∈ range L, w j * (η * (vr θ n j ^ 2 / 2 * Real.exp (-zeta η i)))
        * (Qv (ratios (Yl p θ z (2 * W + 1)) η L) δ (K₀ + 1) (zeta η i / vr θ n j) h - zeta η i / vr θ n j) := by
    rw [sum_flatMap, list_range_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_map, list_range_sum]; rfl
  rw [htot]
  refine le_trans ?_ (sum_le_sum hval)
  -- compare with the potential
  have hpot : 16 / I * (EE p θ n a - EE p θ n a₀ - 3 * ε₄ * EN p θ n)
      ≤ ∑ j ∈ range (2 * n + 1), w j * (a j - vr θ n j / 2 * (1 + ε₄)) := by
    unfold EE EN
    rw [← hl]
    have e : 16 / I * (l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p) * Real.log (a j)
        - l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p) * Real.log (a₀ j)
        - 3 * ε₄ * (l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p)))
        = ∑ j ∈ range (2 * n + 1), 16 / I * (l * vr θ n j ^ (-p)
          * (Real.log (a j) - Real.log (a₀ j) - 3 * ε₄)) := by
      simp only [mul_sum]
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine sum_le_sum fun j hj => ?_
    have hv := vr_pos hθ0 n j
    have hvp := Real.rpow_pos_of_pos hv (-p)
    have haj := a1 j hj
    have g1 : Real.log (a₀ j) = Real.log (vr θ n j / 2) + Real.log (1 - ε₄) :=
      Real.log_mul (by positivity) (by linarith)
    have g2 : -(2 * ε₄) ≤ Real.log (1 - ε₄) := by
      have h5 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - ε₄)
      have h6 : (1 - ε₄)⁻¹ ≤ 1 + 2 * ε₄ := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    have g3 : Real.log (a j) - Real.log (vr θ n j / 2) ≤ a j / (vr θ n j / 2) - 1 := by
      rw [← Real.log_div haj.ne' (by positivity)]
      exact Real.log_le_sub_one_of_pos (by positivity)
    have e2 : w j * (a j - vr θ n j / 2 * (1 + ε₄))
        = 16 / I * (l * vr θ n j ^ (-p) * (a j / (vr θ n j / 2) - 1 - ε₄)) := by
      simp only [w]; field_simp; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    linarith
  refine le_trans ?_ hpot
  have hpt : ∀ t ∈ h, t - (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * ρ ^ (1 - β) * t ^ β
      ≤ 16 / I * (if ρ ≤ t then I / 16 * t ^ p else -(C * t)) := by
    intro t ht
    have ht0 := h0 t ht
    have htb : 0 ≤ t ^ β := Real.rpow_nonneg ht0 _
    have hρb : 0 ≤ ρ ^ (1 - β) := Real.rpow_nonneg hρ0.le _
    have hRb : 0 ≤ 16 / I * (8 * R ^ (1 - p) / (1 - p)) := by positivity
    split_ifs with h1
    · have h2 : 0 < t := lt_of_lt_of_le hρ0 h1
      have h3 : t ≤ t ^ p := by
        calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ p := Real.rpow_le_rpow_of_exponent_ge h2 (hle1 t ht) hp2.le
      have h4 : 16 / I * (I / 16 * t ^ p) = t ^ p := by field_simp
      have h5 : 0 ≤ (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * ρ ^ (1 - β) * t ^ β := by positivity
      rw [h4]; linarith
    · push Not at h1
      have h2 : t ≤ ρ ^ (1 - β) * t ^ β := by
        rcases ht0.eq_or_lt with h3 | h3
        · rw [← h3]; exact mul_nonneg hρb (Real.rpow_nonneg le_rfl _)
        · calc t = t ^ (1 - β) * t ^ β := by rw [← Real.rpow_add h3]; simp
            _ ≤ _ := by gcongr; linarith
      have h4 : 16 / I * (C * t) ≤ 16 / I * (8 * R ^ (1 - p) / (1 - p)) * t := by
        have h6 := mul_le_mul_of_nonneg_right hCb ht0
        calc _ ≤ 16 / I * (8 * R ^ (1 - p) / (1 - p) * t) :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = _ := by ring
      have h5 : (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * t
          ≤ (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * (ρ ^ (1 - β) * t ^ β) := by gcongr
      linarith
  have hsum := sum_map_le h hpt
  rw [sum_map_sub', List.sum_map_mul_left, List.sum_map_mul_left, List.map_id'] at hsum
  have hfin : (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * ρ ^ (1 - β) * (h.map fun t => t ^ β).sum
      ≤ ε / 2 := by
    calc _ ≤ (1 + 16 / I * (8 * R ^ (1 - p) / (1 - p))) * ρ ^ (1 - β) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact hK
  have hlast := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 16 / I)
  rw [mul_add] at hlast
  have : 16 / I * (EE p θ n a - EE p θ n a₀ - 3 * ε₄ * EN p θ n)
      = 16 / I * EE p θ n a - 16 / I * EE p θ n a₀ - 16 / I * (3 * ε₄ * EN p θ n) := by ring
  rw [this]
  linarith

/-- **Unconditional lower bound**: every exponent `q > 3/2`. For all large `T` there is a convex
function with 1-Lipschitz gradient on which every list of `T` nonnegative steps has error at least
`T^(-q)`. -/
theorem three_halves (q : ℝ) (hq : 3 / 2 < q) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x xs : EuclideanSpace ℝ (Fin d)), SmoothConvex f xs ∧ ‖x - xs‖ ≤ 1 ∧
        ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) →
          (T : ℝ) ^ (-q) ≤ f (GD.run (gradient f) x h) - f xs :=
  three_halves_of_timerLaw (fun _ h1 h2 => timerLaw_three_halves h1 h2) q hq

/-- The bound with exponent `100000/66783 ≈ 1.49739`, given the timer law in the remaining range
`2/3 ≤ β < 0.66783`. `Sharp.lean` proves that hypothesis. -/
theorem lower_bound_of_timerLaw_above
    (timer : ∀ β : ℝ, 2 / 3 ≤ β → β < 66783 / 100000 → TimerLaw β)
    (q : ℝ) (hq : 100000 / 66783 < q) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x xs : EuclideanSpace ℝ (Fin d)), SmoothConvex f xs ∧ ‖x - xs‖ ≤ 1 ∧
        ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) →
          (T : ℝ) ^ (-q) ≤ f (GD.run (gradient f) x h) - f xs :=
  lower_bound_of_timerLaw (fun β h1 h2 => (lt_or_ge β (2 / 3)).elim
    (fun h => timerLaw_three_halves h1 h) fun h => timer β h h2) q hq

end Lower
#print axioms Lower.lower_bound_of_timerLaw_above
#print axioms Lower.timerLaw_three_halves
#print axioms Lower.three_halves
