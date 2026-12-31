import LeanCertificates.Lower.Bounds
import LeanCertificates.Lower.Strong

/-! # Choice of the window, the grid and the exact action -/

open Finset Filter Topology

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

attribute [local irreducible] dat mean

/-- Gain of one step: `g t^p` for a large step, a linear loss for a small one. -/
noncomputable def ss (ρ g C : ℝ) (t : ℝ) : ℝ := if ρ ≤ t then g * t ^ p₀ else -(C * t)

/-- A grid on which every schedule gains, up to a fixed constant. -/
structure Setup (ρ g C θ z D ε V : ℝ) (W n : ℕ) (mm : ℝ → ℕ) : Prop where
  hθ : 1 < θ
  hθ2 : θ ≤ 2
  hz : 0 < z
  hzW : z * θ ^ (W + 1) = 1
  hnW : 2 * n < W
  hD1 : 1 ≤ D
  hD : ∑ m ∈ range (2 * W + 1), yy p₀ θ z (2 * W + 1) m ≤ D
  hV : 1 ≤ V
  hε : 0 < ε
  hε1 : ε ≤ 1
  e1 : 3 * V * (θ - 1) ≤ ε / 4
  hnV : θ ^ (n + 1) ≤ V
  hmm : ∀ t, ρ ≤ t → t ≤ 1 → mm t ≤ n ∧ (θ ^ mm t)⁻¹ ≤ t ∧ t ≤ θ * (θ ^ mm t)⁻¹
  gain : ∃ K : ℝ, ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) → (l.map (ss ρ g C)).sum - K
    ≤ ∑ j ∈ range (2 * n + 1), uu θ n j * act (TT θ z D ε ρ W n mm) l (fun j => vr θ n j / 2) j

/-- Roots of `1.7` enter every neighborhood of one. -/
theorem exists_root {P : ℝ → Prop} (h : ∀ᶠ θ in 𝓝[>] (1 : ℝ), P θ) :
    ∃ (θ : ℝ) (N : ℕ), 1 < θ ∧ 0 < N ∧ θ ^ N = 17 / 10 ∧ P θ := by
  have h1 : Tendsto (fun N : ℕ => (17 / 10 : ℝ) ^ (1 / ((N : ℝ) + 1))) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
    · have := (Real.continuousAt_const_rpow (a := (17 / 10 : ℝ)) (b := 0) (by norm_num)).tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.rpow_zero] at this; exact this
    · exact Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨N, h2, h3⟩ := ((h1.eventually h).and (h1.eventually self_mem_nhdsWithin)).exists
  refine ⟨_, N + 1, h3, by omega, ?_, h2⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one]

set_option maxHeartbeats 4000000 in
theorem exists_setup {β ε : ℝ} (hβ : β < p₀) (hε : 0 < ε) :
    ∃ (ρ C θ z D ε₃ V : ℝ) (W n : ℕ) (mm : ℝ → ℕ), 0 < ρ ∧ 0 ≤ C ∧ (1 + 200000 * C) * ρ ^ (1 - β) ≤ ε ∧
      Setup ρ (1 / 200000) C θ z D ε₃ V W n mm := by
  have hp : 0 < p₀ := by norm_num
  have hp2 : p₀ < 1 := by norm_num
  obtain ⟨C₀, hC₀, hpol⟩ := table_pol
  have hrz := rz_pos
  obtain ⟨τ, hτ, hτ1, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 10000000 ∧
      4 * τ / (1 / 4 ^ 16) * (2 / rz) * (4 / p₀) ≤ 1 / 200000 := by
    refine ⟨min (1 / 10000000) (rz * p₀ / (200000 * 32 * 4 ^ 16)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 4 * (rz * p₀ / (200000 * 32 * 4 ^ 16)) / (1 / 4 ^ 16) * (2 / rz) * (4 / p₀) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨S, hS0, hS⟩ := gain_window hp hp2 (by norm_num : (0 : ℝ) < 1 / 200000)
  have hI := Ig_ge
  obtain ⟨B, hB1, hB⟩ := strong_window hτ hτ1
  set M := max (max B (Real.exp S)) ((17 / 10) ^ 16) with hM
  have hMB : B ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMS : Real.exp S ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM16 : (17 / 10 : ℝ) ^ 16 ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := hB1.trans hMB
  clear_value M
  have h1p : (0 : ℝ) < 1 - p₀ := by norm_num
  set C₃ := (1 + 200000 * (12 / (1 - p₀))) * (2 * M) ^ (1 - β) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, 2 * M ≤ R ∧ C₃ * R ^ (-(p₀ - β)) ≤ ε := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < p₀ - β)).const_mul C₃
    rw [mul_zero] at h1
    exact ((eventually_ge_atTop (2 * M)).and (h1.eventually (ge_mem_nhds hε))).exists
  have hR0 : 1 ≤ R := by linarith
  set ρ := 2 * M / R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hK : (1 + 200000 * (12 * R ^ (1 - p₀) / (1 - p₀))) * ρ ^ (1 - β) ≤ ε := by
    refine le_trans ?_ hR2
    have a1 : 1 ≤ R ^ (1 - p₀) := Real.one_le_rpow hR0 h1p.le
    have a2 : ρ ^ (1 - β) = (2 * M) ^ (1 - β) * R ^ (-(1 - β)) := by
      rw [hρ, Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith)]; rfl
    have a3 : R ^ (-(p₀ - β)) = R ^ (1 - p₀) * R ^ (-(1 - β)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [a2, a3, hC₃]
    have a4 : 1 + 200000 * (12 * R ^ (1 - p₀) / (1 - p₀))
        ≤ (1 + 200000 * (12 / (1 - p₀))) * R ^ (1 - p₀) := by
      have : 200000 * (12 * R ^ (1 - p₀) / (1 - p₀)) = 200000 * (12 / (1 - p₀)) * R ^ (1 - p₀) := by ring
      rw [this]; linarith
    calc _ ≤ (1 + 200000 * (12 / (1 - p₀))) * R ^ (1 - p₀) * ((2 * M) ^ (1 - β) * R ^ (-(1 - β))) := by gcongr
      _ = _ := by ring
  obtain ⟨ε₃, hε30, hε31, hε32⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      e * (3 / 2 * ((4 * R + 1) * (2 * R))) ≤ ρ ^ p₀ * (1 / 200000) := by
    have : 0 < ρ ^ p₀ := Real.rpow_pos_of_pos hρ0 _
    refine ⟨min 1 (ρ ^ p₀ * (1 / 200000) / (3 / 2 * ((4 * R + 1) * (2 * R)))), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨l₀, hl00, hl₀⟩ := riem_gain p₀ (4 * R + 1) (by positivity : 0 < 1 / 200000 / (4 * R + 1))
  -- the mesh
  obtain ⟨θ, N, hθ, hN, hθN, hBθ, hθ3, hθ4, hθ5⟩ := exists_root (P := fun θ => (∀ Q : ℕ, ∃ (W : ℕ) (z D : ℝ), Q < W ∧ 0 < z ∧
      z * θ ^ (W + 1) = 1 ∧ 1 ≤ D ∧ ∑ m ∈ range (2 * W + 1), yy p₀ θ z (2 * W + 1) m ≤ D ∧
      ∀ a b : ℕ, W ≤ a + Q → b ≤ W + Q + 1 → B * θ ^ a ≤ θ ^ W → B * θ ^ W ≤ θ ^ b →
        WindowOK p₀ θ z (1 / 4 ^ 16) τ D (2 * W + 1) (Ico a b) ∧
        (∀ i ∈ Ico a b, ∀ j ∈ Ico a b, ul (Xg θ z i) * (Xg θ z j ^ (-p₀) * rq (Xg θ z j))
          ≤ (1 - τ) * (kap p₀ θ z (2 * W + 1) i j / D) * ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * rq (Xg θ z i)) ∧
        877 / 1000 * ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * rq (Xg θ z i)
          ≤ ∑ i ∈ Ico a b, Xg θ z i ^ (-p₀) * ul (Xg θ z i)) ∧
      θ - 1 < ε₃ / (48 * R) ∧ θ - 1 < l₀ ∧ C₀ * (θ - 1) < 1 / 200000) (by
    have k : Tendsto (fun θ : ℝ => θ - 1) (𝓝[>] 1) (𝓝 0) := by
      have : Tendsto (fun θ : ℝ => θ - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    have k2 := k.const_mul C₀
    rw [mul_zero] at k2
    exact hB.and ((k.eventually (gt_mem_nhds (by positivity))).and ((k.eventually (gt_mem_nhds hl00)).and
      (k2.eventually (gt_mem_nhds (by norm_num))))))
  have hθ0 : 0 < θ := by linarith
  have hθ2 : θ ≤ 2 := by
    have : θ ^ 1 ≤ θ ^ N := pow_le_pow_right₀ hθ.le hN
    rw [pow_one, hθN] at this; linarith
  have hθ3' : 3 * (4 * R) * (θ - 1) ≤ ε₃ / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hθ3; linarith
  obtain ⟨po, hpo⟩ := hpol θ N hθ hN hθN
  obtain ⟨n, hn1, hn2⟩ := exists_near hθ hθ2 hR0
  set l := Real.log θ with hl
  have hl0 : 0 < l := Real.log_pos hθ
  have hlθ : l ≤ θ - 1 := Real.log_le_sub_one_of_pos hθ0
  have hpow : ∀ k : ℕ, Real.exp (l * k) = θ ^ k := fun k => by
    rw [mul_comm, Real.exp_natCast_mul, hl, Real.exp_log hθ0]
  have hln : l * n ≤ 2 * R := by
    have h1 := Real.add_one_le_exp (l * n)
    rw [hpow] at h1; linarith
  have hl1 : l ≤ 1 := by linarith
  obtain ⟨W, z, D, hW, hz, hzW, hD1, hD, hwin⟩ := hBθ (2 * n)
  have hEN0 : 0 ≤ EN p₀ θ n := mul_nonneg hl0.le (sum_nonneg fun j _ => Real.rpow_nonneg (vr_pos hθ0 n j).le _)
  have hENb : EN p₀ θ n ≤ (4 * R + 1) * (2 * R) := by
    have h1 : ∀ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) ≤ 2 * R := by
      intro j _
      have h2 : (θ ^ n)⁻¹ ≤ vr θ n j := by
        unfold vr; rw [← one_div]; gcongr; exact one_le_pow₀ hθ.le
      calc _ ≤ (θ ^ n)⁻¹ ^ (-p₀) := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
        _ = (θ ^ n) ^ p₀ := by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        _ ≤ (θ ^ n) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hθ.le) hp2.le
        _ ≤ _ := by rw [Real.rpow_one]; exact hn2
    have h2 := sum_le_sum h1
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    push_cast at h2
    calc EN p₀ θ n ≤ l * ((2 * n + 1) * (2 * R)) := mul_le_mul_of_nonneg_left h2 hl0.le
      _ = (2 * (l * n) + l) * (2 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the power of `θ` attached to a large step
  have hmm : ∀ t, ρ ≤ t → t ≤ 1 → ∃ m : ℕ, m ≤ n ∧ (θ ^ m)⁻¹ ≤ t ∧ t ≤ θ * (θ ^ m)⁻¹ ∧ M ≤ θ ^ (n - m) := by
    intro t ht ht1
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
    refine ⟨m, b4, b1, b2, ?_⟩
    have h1 : θ ^ (n - m) * θ ^ m = θ ^ n := by rw [← pow_add]; congr 1; omega
    have h2 : M * θ ^ m ≤ θ ^ (n - m) * θ ^ m := by rw [h1]; linarith
    exact le_of_mul_le_mul_right h2 hθm
  choose! mm m1 m2 m3 m4 using hmm
  set C := 3 / 2 * (θ * (l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p₀))) with hC
  have hsum0 : 0 ≤ l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p₀) :=
    mul_nonneg hl0.le (sum_nonneg fun j _ => Real.rpow_nonneg (vr_pos hθ0 n j).le _)
  have hCb : C ≤ 12 * R ^ (1 - p₀) / (1 - p₀) := by
    have h1 := rate_sum hθ hθ2 h1p (by linarith) hR0 hn2
    calc C ≤ 3 / 2 * (2 * (4 * R ^ (1 - p₀) / (1 - p₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hθ2 h1 hsum0 (by norm_num)) (by norm_num)
      _ = _ := by ring
  have hC0 : 0 ≤ C := by positivity
  refine ⟨ρ, C, θ, z, D, ε₃, 4 * R, W, n, mm, hρ0, hC0, ?_, hθ, hθ2, hz, hzW, hW, hD1, hD, by linarith, hε30, hε31, hθ3',
    by rw [pow_succ]; nlinarith [pow_pos hθ0 n], fun t h1 h2 => ⟨m1 t h1 h2, m2 t h1 h2, m3 t h1 h2⟩, ?_⟩
  · refine le_trans ?_ hK
    have : 0 ≤ ρ ^ (1 - β) := Real.rpow_nonneg hρ0.le _
    gcongr
  -- every schedule gains
  obtain ⟨K, hKu⟩ := pot_upper hθ N n
  set z₀ : ℕ → ℝ := fun j => vr θ n j / 2 with hz₀
  have hz0 : ∀ j ∈ range (2 * n + 1), 0 < z₀ j := fun j _ => half_pos (vr_pos hθ0 n j)
  refine ⟨K - VV θ N n [fun _ => false] z₀, fun sch hsch => ?_⟩
  have key : ∃ S' : List (ℤ → Bool), S' ≠ [] ∧ Supp S' (-n + 9 * N) (n - 12 * N) ∧
      VV θ N n [fun _ => false] z₀ + (sch.map (ss ρ (1 / 200000) C)).sum
        ≤ VV θ N n S' (act (TT θ z D ε₃ ρ W n mm) sch z₀) := by
    induction sch with
    | nil => exact ⟨[fun _ => false], by simp, fun Z hZ q _ => by rw [List.mem_singleton.1 hZ], by simp [act]⟩
    | cons t h ih =>
      obtain ⟨S₁, s1, s2, s3⟩ := ih fun x hx => hsch x (by simp [hx])
      obtain ⟨ht0, ht1⟩ := hsch t (by simp)
      set a := act (TT θ z D ε₃ ρ W n mm) h z₀ with ha
      have hapos : ∀ j ∈ range (2 * n + 1), 0 < a j := act_pos hθ hz hD1 h hz0
      have hact : act (TT θ z D ε₃ ρ W n mm) (t :: h) z₀ = TT θ z D ε₃ ρ W n mm t a := rfl
      rw [hact, List.map_cons, List.sum_cons]
      have hss : ss ρ (1 / 200000) C t = if ρ ≤ t then 1 / 200000 * t ^ p₀ else -(C * t) := rfl
      rw [hss]
      unfold TT
      by_cases ht : ρ ≤ t
      · rw [ite_eq_left ht, ite_eq_left ht]
        have q1 := m1 t ht ht1; have q2 := m2 t ht ht1; have q3 := m3 t ht ht1; have b5 := m4 t ht ht1
        set m := mm t with hm
        have htp : 0 < t := lt_of_lt_of_le hρ0 ht
        have b6 : M ≤ θ ^ (n + m) := b5.trans (pow_le_pow_right₀ hθ.le (by omega))
        have b7 : M ≤ θ ^ (n - m + 1) := b5.trans (pow_le_pow_right₀ hθ.le (by omega))
        have h16 : m + 16 * N ≤ n := by
          have : θ ^ (16 * N) ≤ θ ^ (n - m) := by
            rw [mul_comm, pow_mul, hθN]; exact hM16.trans b5
          have := (pow_le_pow_iff_right₀ hθ).1 this
          omega
        have hSl : ∀ k : ℕ, M ≤ θ ^ k → S ≤ l * k := fun k hk => by
          rw [← hpow] at hk; exact Real.exp_le_exp.1 (hMS.trans hk)
        have c1 := hSl _ b6
        have c2 := hSl _ b7
        have hmn : (m : ℝ) ≤ n := by exact_mod_cast q1
        have hlm : l * m ≤ l * n := by gcongr
        push_cast [Nat.cast_sub q1] at c1 c2
        have hsum := hl₀ l (-(l * (n + m))) (2 * n + 1) hl0 (by linarith) (by linarith) (by push_cast; linarith)
        have hint := (abs_le.1 (hS (-(l * (n + m))) (-(l * (n + m)) + l * ((2 * n + 1 : ℕ) : ℝ))
          (by linarith) (by push_cast; linarith))).1
        have hG : Ig p₀ - 1 / 100000 ≤ ∑ j ∈ range (2 * n + 1), l * gg p₀ (-(l * (n + m)) + l * j) := by
          refine le_trans ?_ hsum
          have h1 : l * ((2 * n + 1 : ℕ) : ℝ) ≤ 4 * R + 1 := by push_cast; linarith
          have h2 : 1 / 200000 / (4 * R + 1) * (l * ((2 * n + 1 : ℕ) : ℝ)) ≤ 1 / 200000 := by
            calc _ ≤ 1 / 200000 / (4 * R + 1) * (4 * R + 1) := by gcongr
              _ = _ := by field_simp
          linarith
        obtain ⟨w1, w2, w3⟩ := hwin (W - n - m) (W - n - m + (2 * n + 1)) (by omega) (by omega)
          (by calc _ ≤ θ ^ (n + m) * θ ^ (W - n - m) := by gcongr; exact hMB.trans b6
                _ = θ ^ W := by rw [← pow_add]; congr 1; omega)
          (by calc _ ≤ θ ^ (n - m + 1) * θ ^ W := by gcongr; exact hMB.trans b7
                _ = θ ^ (W - n - m + (2 * n + 1)) := by rw [← pow_add]; congr 1; omega)
        obtain ⟨S', s1', s2', s3'⟩ := pot_large hpo hθ hN hθN hz hzW hW hD1 hε30.le h16 hτ (by linarith) w1 w2 w3 s1 s2 hapos
        refine ⟨S', s1', s2', le_trans ?_ s3'⟩
        have f1 : t ^ p₀ / 2 ≤ ((θ ^ m)⁻¹) ^ p₀ := by
          have h1 : t / 2 ≤ (θ ^ m)⁻¹ := by
            have : 0 < (θ ^ m)⁻¹ := by positivity
            nlinarith
          refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 hp.le)
          rw [Real.div_rpow htp.le (by norm_num)]
          have h2 : (2 : ℝ) ^ p₀ ≤ 2 := by
            calc (2 : ℝ) ^ p₀ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
              _ = 2 := Real.rpow_one 2
          have := Real.rpow_nonneg htp.le p₀
          gcongr
        have f2 : ρ ^ p₀ ≤ t ^ p₀ := Real.rpow_le_rpow hρ0.le ht hp.le
        have f3 : ε₃ * (3 / 2) * EN p₀ θ n ≤ t ^ p₀ * (1 / 200000) := by
          calc _ ≤ ε₃ * (3 / 2) * ((4 * R + 1) * (2 * R)) := by gcongr
            _ = ε₃ * (3 / 2 * ((4 * R + 1) * (2 * R))) := by ring
            _ ≤ _ := hε32
            _ ≤ _ := by gcongr
        have hCl : C₀ * l ≤ 1 / 200000 := (mul_le_mul_of_nonneg_left hlθ hC₀).trans hθ5.le
        have f4 : t ^ p₀ / 2 * (1 / 50000) ≤ ((θ ^ m)⁻¹) ^ p₀ * (∑ j ∈ range (2 * n + 1), l * gg p₀ (-(l * (n + m)) + l * j)
            + 23754 / 1000000 - C₀ * l - 4 * τ / (1 / 4 ^ 16) * (2 / rz) * (4 / p₀)) := by
          have := Real.rpow_nonneg (by positivity : 0 ≤ (θ ^ m)⁻¹) p₀
          exact mul_le_mul f1 (by linarith) (by norm_num) this
        rw [← hl]
        linarith
      · rw [ite_eq_right ht, ite_eq_right ht]
        refine ⟨S₁, s1, s2, le_trans ?_ (pot_small hθ ht0 s1 hapos)⟩
        rw [← hl, ← hC]
        linarith
  obtain ⟨S', k1, -, k3⟩ := key
  have := hKu S' k1 _ (act_pos (ε := ε₃) (ρ := ρ) (W := W) (mm := mm) hθ hz hD1 sch hz0)
  linarith

end Lower.Fix
