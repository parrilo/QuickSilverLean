import LeanCertificates.Lower.LevelsUse
import LeanCertificates.Lower.Cross
import LeanCertificates.Lower.Step

/-! # A window with an explicit independent part -/

open Finset Filter Topology

namespace Lower

local notation "p₀" => (66783 / 100000 : ℝ)

theorem lvl_bounds : ∀ j < 16, 73 / 100 ≤ lvl j ∧ lvl j ≤ 1 := by
  intro j hj
  unfold lvl
  interval_cases j <;> norm_num [Fix.lev]

theorem lvl_c2 : ∀ j < 16, lvl j * (1 + 1 / 100000) * (2273 / 2000)
    < ((j : ℝ) + 3) / ((j : ℝ) + 3 - p₀) := by
  intro j hj
  unfold lvl
  interval_cases j <;> norm_num [Fix.lev]

theorem lvl_c1 : ∀ j < 16, lvl j * (1 + 1 / 100000) * (452 / 625)
    < (1 - 2 / 1000000) * (((j : ℝ) + 3) / ((j : ℝ) + 3 + 267 / 100)) := by
  intro j hj
  unfold lvl
  interval_cases j <;> norm_num [Fix.lev]

theorem ul_bounds {x : ℝ} (hx : 0 ≤ x) : 73 / 100 * rq x ≤ ul x ∧ ul x ≤ rq x := by
  have h1 := Fix.uf_le (J := 16) (lv := lvl) (lb := lbase) (Λ := 1) hx (fun j hj => (lvl_bounds j hj).2)
    (by norm_num [lbase])
  have h2 := Fix.uf_le (J := 16) (lv := fun j => -lvl j) (lb := -lbase) (Λ := -(73 / 100)) hx
    (fun j hj => by linarith [(lvl_bounds j hj).1]) (by norm_num [lbase])
  have e : uf 16 (fun j => -lvl j) (-lbase) x = -ul x := by
    unfold ul uf
    rw [neg_add, ← sum_neg_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun j _ => by ring
  rw [e] at h2
  constructor
  · linarith
  · unfold ul; linarith

theorem uf_smul (J : ℕ) (lv : ℕ → ℝ) (lb c x : ℝ) : uf J (fun j => c * lv j) (c * lb) x = c * uf J lv lb x := by
  unfold uf; rw [mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

/-- **The jump kernel dominates its independent part**, with a little room. -/
theorem kap_low : ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∃ n₀ : ℕ, ∀ (W : ℕ) (z : ℝ), 0 < z → z * θ ^ (W + 1) = 1 →
    2 ^ 16 ≤ θ ^ W → ∀ n, n₀ ≤ n → ∀ i,
      (1 + 1 / 200000) * ul (Xg θ z i) * oo p₀ θ z (n + 1)
        ≤ kap p₀ θ z (2 * W + 1) i n * FF p₀ θ z (2 * W + 1) := by
  have L1 : ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ j ∈ range 16, lvl j * (1 + 1 / 100000) * (2273 / 2000)
      < (1 - θ ^ (-((j : ℝ) + 3))) / (1 - θ ^ (-((j : ℝ) + 3 - p₀))) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact (ratio_lim (b := (j : ℝ) + 3) (c := (j : ℝ) + 3 - p₀) (by
      have : (0 : ℝ) ≤ j := by positivity
      linarith)).eventually_const_lt (lvl_c2 j (mem_range.1 hj))
  have L2 : ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ j ∈ range 17, (if j < 16 then lvl j else lbase) * (1 + 1 / 100000) * (452 / 625)
      < (1 - 2 / 1000000) * ((1 - θ ^ (-((j : ℝ) + 3))) / (1 - θ ^ (-((j : ℝ) + 3 + 267 / 100)))) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    refine ((ratio_lim (b := (j : ℝ) + 3) (c := (j : ℝ) + 3 + 267 / 100) (by positivity)).const_mul
      (1 - 2 / 1000000)).eventually_const_lt ?_
    split_ifs with h
    · exact lvl_c1 j h
    · have : j = 16 := by have := mem_range.1 hj; omega
      subst this; norm_num [lbase]
  filter_upwards [gen_t, gen_s, L1, L2, self_mem_nhdsWithin] with θ gt gs L1 L2 hθ0
  have hθ : (1 : ℝ) < θ := hθ0
  have h0 : 0 < θ := by linarith
  obtain ⟨n₀, hn₀⟩ := mode_ge hθ (δ := 1 / 1000000) (by norm_num) (by norm_num)
  refine ⟨n₀, fun W z hz hzW hW n hn i => ?_⟩
  have gt' := gt W z hz hzW hW
  have gs' := gs W z hz hzW hW
  have hp := params (p := p₀) (by norm_num) (by norm_num) hθ
  set P := 2 * W + 1 with hP
  have hF := FF_pos (p := p₀) (P := P) hθ hz (by omega)
  have ho := oo_pos (p := p₀) hθ hz (n + 1)
  have hu : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hs : 0 < (θ ^ (267 / 100 : ℝ))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos h0 _)
  have hs1 : (θ ^ (267 / 100 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hθ.le (by norm_num))
  have et : ∀ j : ℕ, θ⁻¹ ^ (j + 3) * θ ^ p₀ = θ ^ (-((j : ℝ) + 3 - p₀)) := fun j => by
    rw [pow_eq_rpow h0, ← Real.rpow_add h0]; congr 1; ring
  have es : ∀ j : ℕ, θ⁻¹ ^ (j + 3) * (θ ^ (267 / 100 : ℝ))⁻¹ = θ ^ (-((j : ℝ) + 3 + 267 / 100)) := fun j => by
    rw [pow_eq_rpow h0, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]; congr 1; ring
  have lt1 : ∀ c : ℝ, 0 < c → 0 < 1 - θ ^ (-c) := fun c hc => by
    have := Real.rpow_lt_one_of_one_lt_of_neg hθ (show -c < 0 by linarith); linarith
  have hjp : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 3 - p₀ := fun j => by
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  -- one mode, from the two scalar conditions
  have mode : ∀ (j : ℕ) (l : ℝ), 73 / 100 ≤ l → l ≤ 1 →
      l * (1 + 1 / 100000) * (2273 / 2000) * (1 - θ⁻¹ ^ (j + 3) * θ ^ p₀) ≤ 1 - θ⁻¹ ^ (j + 3) →
      l * (1 + 1 / 100000) * (452 / 625) * (1 - θ⁻¹ ^ (j + 3) * (θ ^ (267 / 100 : ℝ))⁻¹)
        ≤ (1 - θ⁻¹ ^ (j + 3)) * (1 - 2 / 1000000) →
      (1 + 1 / 200000) * l * (oo p₀ θ z (n + 1) / FF p₀ θ z P) ≤ Ed (θ⁻¹ ^ (j + 3)) (yy p₀ θ z P) n := by
    intro j l l1 l2 c1 c2
    have hd1 : 0 ≤ 1 - θ⁻¹ ^ (j + 3) * θ ^ p₀ := by rw [et]; exact (lt1 _ (hjp j)).le
    have hd2 : 0 ≤ 1 - θ⁻¹ ^ (j + 3) * (θ ^ (267 / 100 : ℝ))⁻¹ := by rw [es]; exact (lt1 _ (by positivity)).le
    have hl0 : 0 ≤ l * (1 + 1 / 100000) := by linarith
    have := hn₀ z hz P (by omega) n hn j (l * (1 + 1 / 100000)) hl0
      (by
        have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gt' hl0) hd1
        have a2 := mul_le_mul_of_nonneg_right c1 hF.le
        linarith)
      (by
        have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gs' hl0) hd2
        have a2 := mul_le_mul_of_nonneg_right c2 hF.le
        linarith)
    rw [← mul_div_assoc, div_le_iff₀ hF]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ho.le) this
    linarith
  have hr : ∀ {A B C D : ℝ}, 0 < D → C < A / D → C * D ≤ A := fun hD h => ((lt_div_iff₀ hD).1 h).le
  have hk := kap_ge (p := p₀) (z := z) (P := P) (n := n) (i := i) (J := 16)
    (lv := fun j => (1 + 1 / 200000) * lvl j) (lb := (1 + 1 / 200000) * lbase)
    (c := oo p₀ θ z (n + 1) / FF p₀ θ z P) hθ hz ?_ ?_
  · rw [uf_smul, ← mul_div_assoc, div_le_iff₀ hF] at hk
    exact hk
  · intro j hj
    refine mode j _ (lvl_bounds j hj).1 (lvl_bounds j hj).2 ?_ ?_
    · have := L1 j (mem_range.2 hj)
      rw [lt_div_iff₀ (lt1 _ (hjp j))] at this
      rw [et, pow_eq_rpow h0]; exact this.le
    · have := L2 j (mem_range.2 (by omega))
      rw [ite_eq_left hj, ← mul_div_assoc (1 - 2 / 1000000 : ℝ), lt_div_iff₀ (lt1 _ (by positivity))] at this
      rw [es, pow_eq_rpow h0]; linarith
  · intro j hj
    have ha : θ⁻¹ ^ (j + 3) ≤ θ⁻¹ ^ (16 + 3) := pow_le_pow_of_le_one hu.le hu1.le (by omega)
    have ha0 : 0 < θ⁻¹ ^ (j + 3) := by positivity
    refine mode j _ (by norm_num [lbase]) (by norm_num [lbase]) ?_ ?_
    · have h1 : 1 - θ⁻¹ ^ (j + 3) * θ ^ p₀ ≤ 1 - θ⁻¹ ^ (j + 3) := by nlinarith [hp.2.2.1]
      have h2 : 0 ≤ 1 - θ⁻¹ ^ (j + 3) * θ ^ p₀ := by rw [et]; exact (lt1 _ (hjp j)).le
      refine le_trans (mul_le_of_le_one_left h2 (by norm_num [lbase])) h1
    · have := L2 16 (by simp)
      rw [ite_eq_right (by norm_num), ← mul_div_assoc (1 - 2 / 1000000 : ℝ), lt_div_iff₀ (lt1 _ (by positivity)),
        ← es, ← pow_eq_rpow h0] at this
      set s := (θ ^ (267 / 100 : ℝ))⁻¹
      set a := θ⁻¹ ^ (j + 3)
      set a₀ := θ⁻¹ ^ (16 + 3)
      have hd : 0 < 1 - a₀ * s := by rw [es]; exact lt1 _ (by positivity)
      have hd2 : 0 < 1 - a * s := by nlinarith
      have h1 : (1 - a₀) * (1 - a * s) ≤ (1 - a) * (1 - a₀ * s) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right this.le hd2.le
      refine le_of_mul_le_mul_right ?_ hd
      nlinarith

/-- `repair`, recording also the lower bound for the corrected kernel. -/
theorem repair' {A : Finset ℕ} (hA : A.Nonempty) {N r : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} {τ c : ℝ}
    (hN : ∀ i ∈ A, 0 < N i) (hr : ∀ i ∈ A, 0 < r i) (hκ : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ κ i j)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc : 0 < c)
    (row1 : ∀ i ∈ A, ∑ j ∈ A, κ i j ≤ r i) (row2 : ∀ i ∈ A, (1 - τ) * r i ≤ ∑ j ∈ A, κ i j)
    (col1 : ∀ j ∈ A, ∑ i ∈ A, N i * κ i j ≤ N j * r j)
    (col2 : ∀ j ∈ A, (1 - τ) * (N j * r j) ≤ ∑ i ∈ A, N i * κ i j)
    (low : ∀ i ∈ A, ∀ j ∈ A, c * (r i * (N j * r j)) ≤ κ i j * ∑ i ∈ A, N i * r i) :
    ∃ π : ℕ → ℕ → ℝ, (∀ i ∈ A, ∀ j ∈ A, 0 ≤ π i j) ∧ (∀ i ∈ A, ∑ j ∈ A, π i j = r i) ∧
      (∀ j ∈ A, ∑ i ∈ A, N i * π i j = N j * r j) ∧
      (∀ i ∈ A, ∀ j ∈ A, π i j ≤ (1 + 4 * τ / c) * κ i j) ∧
      ∀ i ∈ A, ∀ j ∈ A, (1 - τ) * κ i j ≤ π i j := by
  set F := ∑ i ∈ A, N i * r i with hF
  have ho : ∀ i ∈ A, 0 < N i * r i := fun i hi => mul_pos (hN i hi) (hr i hi)
  have hF0 : 0 < F := sum_pos ho hA
  let α : ℕ → ℝ := fun i => r i - (1 - τ) * ∑ j ∈ A, κ i j
  let γ : ℕ → ℝ := fun j => N j * r j - (1 - τ) * ∑ i ∈ A, N i * κ i j
  have h1τ : 0 ≤ 1 - τ := by linarith
  have α1 : ∀ i ∈ A, τ * r i ≤ α i := fun i hi => by
    have := mul_le_mul_of_nonneg_left (row1 i hi) h1τ
    simp only [α]; linarith
  have α2 : ∀ i ∈ A, α i ≤ 2 * τ * r i := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_left (row2 i hi) h1τ
    have h2 := mul_nonneg (sq_nonneg τ) (hr i hi).le
    simp only [α]; nlinarith
  have γ1 : ∀ j ∈ A, τ * (N j * r j) ≤ γ j := fun j hj => by
    have := mul_le_mul_of_nonneg_left (col1 j hj) h1τ
    simp only [γ]; linarith
  have γ2 : ∀ j ∈ A, γ j ≤ 2 * τ * (N j * r j) := fun j hj => by
    have h1 := mul_le_mul_of_nonneg_left (col2 j hj) h1τ
    have h2 := mul_nonneg (sq_nonneg τ) (ho j hj).le
    simp only [γ]; nlinarith
  set b := ∑ j ∈ A, γ j with hb
  have hb' : ∑ i ∈ A, N i * α i = b := by
    simp only [hb, α, γ, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hb1 : τ * F ≤ b := by rw [hF, mul_sum]; exact sum_le_sum γ1
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine ⟨fun i j => (1 - τ) * κ i j + α i * γ j / b, fun i hi j hj => ?_, fun i hi => ?_,
    fun j hj => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · have a1 := (mul_pos hτ (hr i hi)).le.trans (α1 i hi)
    have a2 := (mul_pos hτ (ho j hj)).le.trans (γ1 j hj)
    have := hκ i hi j hj
    positivity
  · rw [sum_add_distrib, ← mul_sum, ← Finset.sum_div, ← mul_sum, ← hb]
    simp only [α]; field_simp; ring
  · have e : ∀ i ∈ A, N i * ((1 - τ) * κ i j + α i * γ j / b)
        = (1 - τ) * (N i * κ i j) + N i * α i * (γ j / b) := fun i _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← sum_mul, hb']
    simp only [γ]; field_simp; ring
  · have a0 := hκ i hi j hj
    have a1 : α i * γ j / b ≤ 4 * τ * (r i * (N j * r j)) / F := by
      rw [div_le_div_iff₀ hb0 hF0]
      have h1 : α i * γ j ≤ (2 * τ * r i) * (2 * τ * (N j * r j)) :=
        mul_le_mul (α2 i hi) (γ2 j hj) ((mul_pos hτ (ho j hj)).le.trans (γ1 j hj))
          (by have := hr i hi; positivity)
      have h2 : 0 < r i * (N j * r j) := mul_pos (hr i hi) (ho j hj)
      calc α i * γ j * F ≤ (2 * τ * r i) * (2 * τ * (N j * r j)) * F := by gcongr
        _ = 4 * τ * (r i * (N j * r j)) * (τ * F) := by ring
        _ ≤ 4 * τ * (r i * (N j * r j)) * b := mul_le_mul_of_nonneg_left hb1 (by positivity)
    have a2 : 4 * τ * (r i * (N j * r j)) / F ≤ 4 * τ / c * κ i j := by
      rw [div_le_iff₀ hF0]
      calc 4 * τ * (r i * (N j * r j)) = 4 * τ / c * (c * (r i * (N j * r j))) := by field_simp
        _ ≤ 4 * τ / c * (κ i j * F) := mul_le_mul_of_nonneg_left (low i hi j hj) (by positivity)
        _ = _ := by ring
    nlinarith [mul_nonneg hτ.le a0]
  · have a1 := (mul_pos hτ (hr i hi)).le.trans (α1 i hi)
    have a2 := (mul_pos hτ (ho j hj)).le.trans (γ1 j hj)
    have : 0 ≤ α i * γ j / b := by positivity
    linarith

/-- **The window for the sharp constant.** On a wide window the truncated jump kernel is almost
invariant, dominates its independent part, and the fresh fraction is at least `.877`. -/
theorem strong_window {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10000000) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ Q : ℕ, ∃ (W : ℕ) (z D : ℝ), Q < W ∧ 0 < z ∧
      z * θ ^ (W + 1) = 1 ∧ 1 ≤ D ∧ ∑ m ∈ range (2 * W + 1), yy p₀ θ z (2 * W + 1) m ≤ D ∧
      ∀ a b : ℕ, W ≤ a + Q → b ≤ W + Q + 1 → B * θ ^ a ≤ θ ^ W → B * θ ^ W ≤ θ ^ b →
        WindowOK p₀ θ z (1 / 4 ^ 16) τ D (2 * W + 1) (Ico a b) ∧
        (∀ i ∈ Ico a b, ∀ j ∈ Ico a b, ul (Xg θ z i) * (Xg θ z j ^ (-p₀) * rq (Xg θ z j))
          ≤ (1 - τ) * (kap p₀ θ z (2 * W + 1) i j / D) * ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * rq (Xg θ z i)) ∧
        877 / 1000 * ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * rq (Xg θ z i)
          ≤ ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * ul (Xg θ z i) := by
  obtain ⟨c, hc, h3⟩ := Fix.aux_sound Fix.check3
  obtain ⟨B₁, hB1, H1⟩ := restart_window (p := p₀) (by norm_num) (by norm_num) hτ (by linarith)
  set ε := min (1 / 10000000) (c / 12) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨B₂, hB2, H2⟩ := window_mass (p := p₀) (ε := ε) (by norm_num) (by norm_num) hε0
    ((min_le_left _ _).trans (by norm_num))
  refine ⟨max B₁ B₂, hB1.trans (le_max_left _ _), ?_⟩
  filter_upwards [h3, kap_low, self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (1:ℝ) < 2 by norm_num)]
    with θ h3 hk hθ0 hθ2 Q
  have hθ : (1 : ℝ) < θ := hθ0
  have h0 : 0 < θ := by linarith
  obtain ⟨n₀, hn₀⟩ := hk
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (2 ^ 16 : ℝ) hθ
  obtain ⟨W, z, D, hQW, hz, hzW, hD1, hD, hwin⟩ := H1 θ hθ hθ2.2 (Q + n₀ + R)
  have hW16 : 2 ^ 16 ≤ θ ^ W := hR.le.trans (pow_le_pow_right₀ hθ.le (by omega))
  refine ⟨W, z, D, by omega, hz, hzW, hD1, hD, fun a b ha hb hBa hBb => ?_⟩
  have hθa : 0 < θ ^ a := by positivity
  have hθW : 0 < θ ^ W := by positivity
  have w := hwin a b (by omega) (by omega)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hθa.le).trans hBa)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hθW.le).trans hBb)
  have hbP : b ≤ 2 * W + 1 := by omega
  have mass := H2 θ hθ W z hz hzW (le_trans (by norm_num) hW16) a b
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hθa.le).trans hBa)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hθW.le).trans hBb) hbP
  set P := 2 * W + 1 with hP
  have hF := FF_pos (p := p₀) (P := P) hθ hz (by omega)
  set F := FF p₀ θ z P
  have hX := Xg_pos hθ hz
  have hoo : ∀ m, 0 < oo p₀ θ z m := oo_pos hθ hz
  have eoo : ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * rq (Xg θ z i) = ∑ i ∈ Ico a b, oo p₀ θ z (i + 1) := rfl
  have hε1 : ε ≤ 1 / 10000000 := min_le_left _ _
  have hD0 : 0 < D := by linarith
  refine ⟨w, fun i hi j hj => ?_, ?_⟩
  · have hkap := hn₀ W z hz hzW hW16 j (by have := (mem_Ico.1 hj).1; omega) i
    -- the normalization is close to one
    have hDu : (1 - τ) * D ≤ 1 := by
      have h1 := w.col2 j hj
      simp only [mul_div_assoc'] at h1
      rw [← Finset.sum_div, le_div_iff₀ hD0, ← oo_succ] at h1
      have h2 : ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * kap p₀ θ z P i j ≤ oo p₀ θ z (j + 1) := by
        calc _ ≤ ∑ i ∈ range P, Xg θ z i ^ (-p₀) * kap p₀ θ z P i j :=
              sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (by have := (mem_Ico.1 hk).2; omega))
                fun k _ _ => mul_nonneg (Real.rpow_nonneg (hX k).le _)
                  (sum_nonneg fun m _ => mul_nonneg (div_nonneg (Mk_nonneg (by positivity)
                    (inv_le_one_of_one_le₀ hθ.le) (hX k).le m) (Hq_pos _).le)
                    (yy_pos (by norm_num) (by norm_num) hθ hz (by omega) _).le)
          _ ≤ _ := by
              rw [kap_inv (p := p₀) hθ hz (by omega) j]
              have : 0 ≤ (θ⁻¹ ^ 3) ^ (j + 1) * oo p₀ θ z 0 := mul_nonneg (by positivity) (hoo 0).le
              linarith
      refine le_of_mul_le_mul_right ?_ (hoo (j + 1))
      linarith
    rw [← oo_succ, eoo]
    set O := oo p₀ θ z (j + 1)
    have hO : 0 < O := hoo _
    have hu0 : 0 ≤ ul (Xg θ z i) := by
      have := (ul_bounds (hX i).le).1
      have := rq_nonneg (hX i).le
      linarith
    have hk0 : 0 ≤ kap p₀ θ z P i j := by
      have : 0 ≤ (1 + 1 / 200000) * ul (Xg θ z i) * O := by positivity
      exact nonneg_of_mul_nonneg_left (this.trans hkap) hF
    have hD2 : 1 ≤ (1 + 1 / 1000000) * (1 / D) := by
      rw [mul_one_div, le_div_iff₀ hD0]; nlinarith
    have e : (1 - τ) * (kap p₀ θ z P i j / D) * ∑ i ∈ Ico a b, oo p₀ θ z (i + 1)
        = (1 - τ) * (1 / D) * (kap p₀ θ z P i j * ∑ i ∈ Ico a b, oo p₀ θ z (i + 1)) := by ring
    rw [e]
    have m1 : (1 - ε) * ((1 + 1 / 200000) * ul (Xg θ z i) * O)
        ≤ kap p₀ θ z P i j * ∑ i ∈ Ico a b, oo p₀ θ z (i + 1) := by
      calc _ ≤ (1 - ε) * (kap p₀ θ z P i j * F) := mul_le_mul_of_nonneg_left hkap (by linarith)
        _ = kap p₀ θ z P i j * ((1 - ε) * F) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left mass hk0
    have hc1 : 0 ≤ (1 - τ) * (1 / D) := mul_nonneg (by linarith) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m1 hc1)
    have hu1 : 0 ≤ ul (Xg θ z i) * O := by positivity
    have num : 1 ≤ (1 - τ) * (1 / D) * ((1 - ε) * (1 + 1 / 200000)) := by
      have h1 : 1 / (1 + 1 / 1000000) ≤ 1 / D := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      have h2 : (1 - 1 / 10000000 : ℝ) * (1 / (1 + 1 / 1000000)) ≤ (1 - τ) * (1 / D) := by
        gcongr; linarith
      have h3 : (1 - 1 / 10000000 : ℝ) * (1 + 1 / 200000) ≤ (1 - ε) * (1 + 1 / 200000) := by gcongr
      calc (1 : ℝ) ≤ (1 - 1 / 10000000) * (1 / (1 + 1 / 1000000)) * ((1 - 1 / 10000000) * (1 + 1 / 200000)) := by
            norm_num
        _ ≤ _ := by gcongr
    calc ul (Xg θ z i) * O ≤ (1 - τ) * (1 / D) * ((1 - ε) * (1 + 1 / 200000)) * (ul (Xg θ z i) * O) :=
          le_mul_of_one_le_left hu1 num
      _ = _ := by ring
  · -- fresh fraction
    have hall := h3 W z hz hzW (le_trans (by norm_num) hW16) (by rw [pt_end]; exact hW16)
    have hl := Real.log_pos hθ
    have e : ∀ x, uf Fix.co3.length (Fix.lvR Fix.a3 Fix.co3) (Fix.a3.1 / Fix.a3.2) x
        = 877 / 1000 * rq x - ul x := by
      intro x
      have hlen : Fix.co3.length = 16 := rfl
      have ha3 : (Fix.a3.1 / Fix.a3.2 : ℝ) = 877 / 1000 - lbase := by norm_num [Fix.a3, lbase]
      unfold uf ul uf
      rw [hlen, ha3]
      have : ∑ j ∈ range 16, (Fix.lvR Fix.a3 Fix.co3 j - (877 / 1000 - lbase)) * (cc x j / Hq x)
          = -∑ j ∈ range 16, (lvl j - lbase) * (cc x j / Hq x) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j hj => ?_
        have : Fix.lvR Fix.a3 Fix.co3 j - (877 / 1000 - lbase) = -(lvl j - lbase) := by
          unfold Fix.lvR lvl; rw [ha3]
          have hj' := mem_range.1 hj
          interval_cases j <;> norm_num [Fix.co3, Fix.lev, lbase]
        rw [this]; ring
      rw [this]; ring
    simp only [e] at hall
    set f : ℕ → ℝ := fun i => Xg θ z i ^ (-p₀) * (877 / 1000 * rq (Xg θ z i) - ul (Xg θ z i)) with hf
    have hab : a ≤ b := by
      have h1 : θ ^ a ≤ θ ^ b := by
        have hB0 := hB1.trans (le_max_left B₁ B₂)
        have h1 := (le_mul_of_one_le_left hθa.le hB0).trans hBa
        exact h1.trans ((le_mul_of_one_le_left hθW.le hB0).trans hBb)
      exact (pow_le_pow_iff_right₀ hθ).1 h1
    have sp : ∀ g : ℕ → ℝ, ∑ i ∈ range P, g i
        = ∑ i ∈ range a, g i + ∑ i ∈ Ico a b, g i + ∑ i ∈ Ico b P, g i := fun g => by
      rw [sum_range_add_sum_Ico _ hab, sum_range_add_sum_Ico _ hbP]
    have hge : ∀ i, -oo p₀ θ z (i + 1) ≤ f i := fun i => by
      have h1 := (ul_bounds (hX i).le).2
      have h2 := rq_nonneg (hX i).le
      have := mul_le_mul_of_nonneg_left (show -rq (Xg θ z i) ≤ 877 / 1000 * rq (Xg θ z i) - ul (Xg θ z i) by
        linarith) (Real.rpow_nonneg (hX i).le (-p₀))
      rw [oo_succ]; simp only [hf]; linarith
    have o1 : -∑ i ∈ range a, oo p₀ θ z (i + 1) ≤ ∑ i ∈ range a, f i := by
      rw [← sum_neg_distrib]; exact sum_le_sum fun i _ => hge i
    have o2 : -∑ i ∈ Ico b P, oo p₀ θ z (i + 1) ≤ ∑ i ∈ Ico b P, f i := by
      rw [← sum_neg_distrib]; exact sum_le_sum fun i _ => hge i
    have s1 := sp f
    have s2 := sp fun i => oo p₀ θ z (i + 1)
    have eF : ∑ i ∈ range P, oo p₀ θ z (i + 1) = F := rfl
    rw [eF] at s2
    have lF : Real.log θ * F ≤ 12 := by
      have h1 := w.cost
      rw [eoo] at h1
      have h2 : F ≤ (1 + 1 / 1000000) * ∑ i ∈ Ico a b, oo p₀ θ z (i + 1) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hl.le
      norm_num at h1; linarith
    have hout : Real.log θ * ∑ i ∈ Ico a b, f i ≤ 0 := by
      have h1 : ∑ i ∈ Ico a b, f i ≤ ∑ i ∈ range P, f i + ε * F := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hl.le
      have h4 : ε * (Real.log θ * F) ≤ c / 12 * 12 := by
        have : 0 ≤ Real.log θ * F := by positivity
        exact mul_le_mul (min_le_right _ _) lF this (by positivity)
      linarith
    have hfin : ∑ i ∈ Ico a b, f i ≤ 0 := by
      by_contra hcon
      have := mul_pos hl (not_le.1 hcon)
      linarith
    have ef : ∑ i ∈ Ico a b, f i = 877 / 1000 * ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * rq (Xg θ z i)
        - ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * ul (Xg θ z i) := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [hf]; ring
    linarith

end Lower
