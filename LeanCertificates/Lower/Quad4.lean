import LeanCertificates.Lower.Quad3

/-! # From the checked bins to the sums over a geometric grid -/

open Finset Filter Topology

namespace Lower.Fix

/-- `K` points per octave, starting at `1/128`. -/
def pt (K a : ℕ) : Knot := Knot.make ((K + a % K) * 2 ^ (a / K)) (K * 128)

theorem pt_x (K a : ℕ) : (pt K a).x = ((K + a % K) * 2 ^ (a / K) : ℕ) / (K * 128 : ℕ) := rfl

theorem pt_mono {K : ℕ} (hK : 0 < K) : Monotone fun a => (pt K a).x := by
  refine monotone_nat_of_le_succ fun a => ?_
  simp only [pt_x]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hm := Nat.mod_lt a hK
  have hd := Nat.div_add_mod a K
  norm_cast
  by_cases h : a % K + 1 < K
  · have e1 : (a + 1) / K = a / K := by
      rw [Nat.div_eq_iff hK]
      constructor
      · rw [mul_comm]; omega
      · have : (a / K) * K = K * (a / K) := mul_comm _ _
        omega
    have e2 : (a + 1) % K = a % K + 1 := by
      have := Nat.div_add_mod (a + 1) K; rw [e1] at this; omega
    rw [e1, e2]; exact Nat.mul_le_mul_right _ (by omega)
  · have e0 : a + 1 = K * (a / K + 1) := by rw [mul_add]; omega
    have e1 : (a + 1) / K = a / K + 1 := by rw [e0, Nat.mul_div_cancel_left _ hK]
    have e2 : (a + 1) % K = 0 := by rw [e0, Nat.mul_mod_right]
    rw [e1, e2, pow_succ, add_zero]
    calc _ ≤ (K + K) * 2 ^ (a / K) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- The whole check. `μ` bounds the coefficients. -/
def aux (A : Array ℤ) (K M : ℕ) (a : ℤ × ℕ) (co : List (ℤ × ℕ)) (μ : ℤ × ℕ) : Bool :=
  0 < K && 0 < a.2 && 0 < μ.2 && 0 ≤ μ.1 && 0 ≤ a.1 * μ.2 + μ.1 * a.2
  && co.all (fun c => 0 < c.2 && c.1 * μ.2 ≤ μ.1 * c.2)
  && allB (fun i => (pt K i).ok A) (M + 1)
  && (sumZ (fun i => bin A a co (pt K i) (pt K (i + 1))) M 0) * (a.2 * μ.2 * 32768 * 66783)
      + (a.1 * μ.2 + μ.1 * a.2) * (S * 66783 + (pt K M).wh * 32768 * 100000) < 0

theorem uf_le {J : ℕ} {lv : ℕ → ℝ} {lb Λ x : ℝ} (hx : 0 ≤ x) (h1 : ∀ j < J, lv j ≤ Λ) (h2 : lb ≤ Λ) :
    uf J lv lb x ≤ Λ * rq x := by
  have hH := Hq_pos x
  have s1 : HasSum (fun j => Λ * (cc x j / Hq x)) (Λ * rq x) := by
    have := ((cc_sum x).div_const (Hq x)).mul_left Λ
    rwa [mul_div_cancel_left₀ _ hH.ne'] at this
  have s2 : HasSum (fun j => lb * (cc x j / Hq x) + if j < J then (lv j - lb) * (cc x j / Hq x) else 0)
      (uf J lv lb x) := by
    refine HasSum.add ?_ ?_
    · have := ((cc_sum x).div_const (Hq x)).mul_left lb
      rwa [mul_div_cancel_left₀ _ hH.ne'] at this
    · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range J)
        (f := fun j => if j < J then (lv j - lb) * (cc x j / Hq x) else 0) (fun j hj => by simp_all)
      rwa [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)] at this
  refine hasSum_le (fun j => ?_) s2 s1
  have hc : 0 ≤ cc x j / Hq x := div_nonneg (cc_nonneg hx j) hH.le
  split_ifs with h
  · have := mul_le_mul_of_nonneg_right (h1 j h) hc
    linarith
  · have := mul_le_mul_of_nonneg_right h2 hc
    linarith

/-- `log θ / (1 - θ^(-p)) → 1/p`. -/
theorem log_ratio : Tendsto (fun θ : ℝ => Real.log θ / (1 - θ ^ (-(66783 / 100000) : ℝ))) (𝓝[>] 1)
    (𝓝 (100000 / 66783)) := by
  have hd : HasDerivAt (fun θ : ℝ => 1 - θ ^ (-(66783 / 100000) : ℝ)) (66783 / 100000) 1 := by
    have := (Real.hasDerivAt_rpow_const (x := (1:ℝ)) (p := -(66783 / 100000)) (Or.inl one_ne_zero)).const_sub 1
    simpa using this
  have hl : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (one_ne_zero (α := ℝ))
  have h1 := hd.tendsto_slope.mono_left (nhdsWithin_mono (1:ℝ) (s := Set.Ioi 1) (t := {1}ᶜ)
    fun x hx => by have : 1 < x := hx; exact this.ne')
  have h2 := hl.tendsto_slope.mono_left (nhdsWithin_mono (1:ℝ) (s := Set.Ioi 1) (t := {1}ᶜ)
    fun x hx => by have : 1 < x := hx; exact this.ne')
  have h3 := h2.div h1 (by norm_num)
  norm_num at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : (1:ℝ) < θ := hθ
  have : θ - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply, slope_def_field, Real.log_one, Real.one_rpow, sub_zero, sub_self]
  field_simp

theorem aux_sound {K M : ℕ} {a μ : ℤ × ℕ} {co : List (ℤ × ℕ)} (h : aux tab K M a co μ = true) :
    ∃ c > 0, ∀ᶠ θ in 𝓝[>] (1 : ℝ), ∀ (W : ℕ) (z : ℝ), 0 < z → z * θ ^ (W + 1) = 1 →
      128 ≤ θ ^ W → (pt K M).x ≤ θ ^ W →
      Real.log θ * ∑ i ∈ range (2 * W + 1), Xg θ z i ^ (-(66783 / 100000) : ℝ)
        * uf co.length (lvR a co) (a.1 / a.2) (Xg θ z i) ≤ -c := by
  simp only [aux, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, ha⟩, hμ⟩, hμ0⟩, hΛ⟩, hco⟩, hok⟩, hsum⟩ := h
  have hS := S_pos
  have snd : ∀ i ≤ M, (pt K i).Sound := fun i hi =>
    Knot.ok_sound (allB_sound hok i (Nat.lt_succ_of_le hi))
  have hcp : ∀ c ∈ co, 0 < c.2 := fun c hc => (hco c hc).1
  have ha' : (0 : ℝ) < a.2 := by exact_mod_cast ha
  have hμ' : (0 : ℝ) < μ.2 := by exact_mod_cast hμ
  have hμ0' : (0 : ℝ) ≤ μ.1 := by exact_mod_cast hμ0
  set Λ : ℝ := a.1 / a.2 + μ.1 / μ.2 with hΛd
  have hΛ0 : 0 ≤ Λ := by
    have h1 : (0 : ℝ) ≤ a.1 * μ.2 + μ.1 * a.2 := by exact_mod_cast hΛ
    have : Λ = (a.1 * μ.2 + μ.1 * a.2) / (a.2 * μ.2) := by rw [hΛd]; field_simp
    rw [this]; positivity
  have hlb : (a.1 / a.2 : ℝ) ≤ Λ := by rw [hΛd]; linarith [div_nonneg hμ0' hμ'.le]
  have hlv : ∀ j < co.length, lvR a co j ≤ Λ := by
    intro j hj
    have hm : co.getD j (0, 1) ∈ co := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have h1 := hco _ hm
    have h2 : (0 : ℝ) < (co.getD j (0, 1)).2 := by exact_mod_cast h1.1
    have h3 : ((co.getD j (0, 1)).1 : ℝ) * μ.2 ≤ μ.1 * (co.getD j (0, 1)).2 := by exact_mod_cast h1.2
    unfold lvR
    rw [hΛd]
    have : ((co.getD j (0, 1)).1 : ℝ) / (co.getD j (0, 1)).2 ≤ μ.1 / μ.2 := by
      rw [div_le_div_iff₀ h2 hμ']; exact h3
    linarith
  -- the bins
  have hbin : ∀ i, i < M → ∃ H : ℝ, (∀ x, (pt K i).x ≤ x → x ≤ (pt K (i + 1)).x →
      x ^ (-(66783 / 100000) : ℝ) * uf co.length (lvR a co) (a.1 / a.2) x ≤ H) ∧
      H * (Real.log (pt K (i + 1)).x - Real.log (pt K i).x) * S ≤ bin tab a co (pt K i) (pt K (i + 1)) :=
    fun i hi => bin_sound (snd i hi.le) (snd (i + 1) hi) ha hcp
  choose! H hH1 hH2 using hbin
  have xpos : ∀ i, 0 < (pt K i).x := fun i => by
    rw [pt_x]; have : 0 < (K + i % K) * 2 ^ (i / K) := by positivity
    have : 0 < K * 128 := by positivity
    positivity
  have tmono : Monotone fun i => Real.log (pt K i).x := fun i j hij =>
    Real.log_le_log (xpos i) (pt_mono hK hij)
  set T : ℝ := ∑ i ∈ range M, H i * (Real.log (pt K (i + 1)).x - Real.log (pt K i).x) with hT
  have hTS : T * S ≤ ((∑ i ∈ range M, bin tab a co (pt K i) (pt K (i + 1)) : ℤ) : ℝ) := by
    rw [hT, sum_mul]; push_cast; exact sum_le_sum fun i hi => hH2 i (mem_range.1 hi)
  have x0 : (pt K 0).x = 1 / 128 := by
    rw [pt_x]; have : (K : ℝ) ≠ 0 := by positivity
    simp; field_simp
  set wM : ℝ := (pt K M).x ^ (-(66783 / 100000) : ℝ) with hwM
  have hwM2 : wM ≤ (pt K M).wh / S := by have := (snd M le_rfl).w2; norm_num [S] at this ⊢; exact this
  have hneg : T + Λ * (1 / 32768) + Λ * (wM * (100000 / 66783)) < 0 := by
    rw [sumZ_eq, zero_add] at hsum
    have h1 : ((∑ i ∈ range M, bin tab a co (pt K i) (pt K (i + 1)) : ℤ) : ℝ)
        * (a.2 * μ.2 * 32768 * 66783)
        + (a.1 * μ.2 + μ.1 * a.2) * (S * 66783 + (pt K M).wh * 32768 * 100000) < 0 := by exact_mod_cast hsum
    have h2 : 0 < (a.2 * μ.2 * 32768 * 66783 : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hTS h2.le
    have h4 : (a.1 * μ.2 + μ.1 * a.2 : ℝ) = Λ * (a.2 * μ.2) := by rw [hΛd]; field_simp
    rw [h4] at h1
    have h5 : Λ * wM ≤ Λ * ((pt K M).wh / S) := by gcongr
    have h6 : Λ * ((pt K M).wh / S) * S = Λ * (pt K M).wh := by field_simp
    have h7 := mul_le_mul_of_nonneg_right h5 hS.le
    rw [h6] at h7
    have h8 := mul_le_mul_of_nonneg_right h7 (show (0:ℝ) ≤ a.2 * μ.2 * 32768 * 100000 by positivity)
    by_contra hcon
    have h9 := mul_nonneg (not_lt.1 hcon) (show (0:ℝ) ≤ S * (a.2 * μ.2 * 32768 * 66783) by positivity)
    have h10 : (T + Λ * (1 / 32768) + Λ * (wM * (100000 / 66783))) * (S * (a.2 * μ.2 * 32768 * 66783))
        = T * S * (a.2 * μ.2 * 32768 * 66783) + Λ * (a.2 * μ.2) * (S * 66783)
          + Λ * wM * S * (a.2 * μ.2 * 32768 * 100000) := by field_simp
    linarith
  set Ch := ∑ i ∈ range M, |H i| with hCh
  -- limit of the error terms
  have lim : Tendsto (fun θ : ℝ => T + Real.log θ * Ch + Λ * (θ ^ 2 * (1 / 32768))
      + Λ * (wM * (Real.log θ / (1 - θ ^ (-(66783 / 100000) : ℝ))))) (𝓝[>] 1)
      (𝓝 (T + 0 * Ch + Λ * (1 ^ 2 * (1 / 32768)) + Λ * (wM * (100000 / 66783)))) := by
    have l1 : Tendsto Real.log (𝓝[>] (1:ℝ)) (𝓝 0) := by
      have := (Real.continuousAt_log (one_ne_zero (α := ℝ))).tendsto
      rw [Real.log_one] at this; exact this.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun θ : ℝ => θ) (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.add (l1.mul_const _)).add (((l2.pow 2).mul_const _).const_mul _)).add
      ((log_ratio.const_mul _).const_mul _)
  rw [zero_mul, add_zero, one_pow, one_mul] at lim
  set v := T + Λ * (1 / 32768) + Λ * (wM * (100000 / 66783))
  refine ⟨-v / 2, by linarith, ?_⟩
  filter_upwards [lim.eventually_lt_const (show v < v / 2 by linarith), self_mem_nhdsWithin] with θ e hθ0
  intro W z hz hzW hW1 hW2
  have hθ : (1 : ℝ) < θ := hθ0
  have h0 : 0 < θ := by linarith
  set l := Real.log θ with hl
  have hl0 : 0 < l := Real.log_pos hθ
  rw [show -(-v / 2) = v / 2 by ring]
  refine le_trans ?_ e.le
  have hz128 : z ≤ 1 / 128 / θ := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have : z * θ ^ (W + 1) = z * θ * θ ^ W := by ring
    nlinarith [mul_pos hz h0]
  set s := Real.log (z * θ) with hs
  have hX : ∀ i, Real.log (Xg θ z i) = s + i * l := fun i => by
    have : Xg θ z i = z * θ * θ ^ i := by unfold Xg; ring
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hs0 : s ≤ Real.log (pt K 0).x := by
    refine Real.log_le_log (by positivity) ?_
    rw [x0]; rw [le_div_iff₀ h0] at hz128; exact hz128
  set κ := fun i => kx s l (Real.log (pt K i).x) with hκ
  have hXp := Xg_pos hθ hz
  -- lower bounds for the negated summand
  have hb2 := bins (g := fun i => -(Xg θ z i ^ (-(66783 / 100000) : ℝ)
    * uf co.length (lvR a co) (a.1 / a.2) (Xg θ z i))) hl0 tmono hs0 M (h := fun i => -H i)
    (fun i hi k h1 h2 => by
      rw [← hX] at h1 h2
      exact neg_le_neg (hH1 i hi _ ((Real.log_le_log_iff (xpos i) (hXp k)).1 h1)
        ((Real.log_lt_log_iff (hXp k) (xpos (i + 1))).1 h2).le))
  simp only [neg_mul, sum_neg_distrib, abs_neg, mul_neg] at hb2
  have k01 : κ 0 ≤ κ M := kx_mono hl0 (tmono (Nat.zero_le M))
  have kMP : κ M ≤ 2 * W + 1 := by
    rw [hκ]; simp only
    rw [kx_le hl0, ← hX, Real.log_le_log_iff (xpos M) (hXp _)]
    refine hW2.trans ?_
    have : Xg θ z (2 * W + 1) = z * θ ^ (W + 1) * θ ^ (W + 1) := by unfold Xg; ring
    rw [this, hzW, one_mul]; exact pow_le_pow_right₀ hθ.le (by omega)
  have low : l * ∑ i ∈ range (κ 0), Xg θ z i ^ (-(66783 / 100000) : ℝ)
      * uf co.length (lvR a co) (a.1 / a.2) (Xg θ z i) ≤ Λ * (θ ^ 2 * (1 / 32768)) := by
    have x1 : Xg θ z (κ 0) ≤ θ / 128 := by
      rcases Nat.eq_zero_or_pos (κ 0) with h | h
      · rw [h]
        have : Xg θ z 0 = z * θ := by unfold Xg; ring
        rw [this]; rw [le_div_iff₀ h0] at hz128
        linarith
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have h1 : k < κ 0 := by omega
        rw [hκ] at h1; simp only at h1
        rw [lt_kx hl0, ← hX, Real.log_lt_log_iff (hXp k) (xpos 0), x0] at h1
        have : Xg θ z (κ 0) = θ * Xg θ z k := by
          rw [hk]; unfold Xg; rw [Nat.succ_eq_add_one, pow_succ θ (k + 1)]; ring
        rw [this]; nlinarith
    have x2 : Xg θ z (κ 0) ≤ 1 := by
      have h1 : κ 0 ≤ W := by
        rw [hκ]; simp only
        rw [kx_le hl0, ← hX, Real.log_le_log_iff (xpos 0) (hXp _), x0]
        have : Xg θ z W = 1 := hzW
        rw [this]; norm_num
      have h2 : Xg θ z (κ 0) ≤ Xg θ z W := by
        unfold Xg; gcongr; exact hθ.le
      exact h2.trans (le_of_eq hzW)
    have h1 := tail_low (p := 66783 / 100000) (by norm_num) hθ hz x2
    have h2 : 2 * l ≤ θ ^ 2 - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < θ ^ 2 by positivity)
      rwa [Real.log_pow] at this
    have h3 : 0 ≤ ∑ m ∈ range (κ 0), oo (66783 / 100000) θ z (m + 1) :=
      sum_nonneg fun m _ => (oo_pos hθ hz _).le
    have h4 : ∑ i ∈ range (κ 0), Xg θ z i ^ (-(66783 / 100000) : ℝ)
        * uf co.length (lvR a co) (a.1 / a.2) (Xg θ z i)
        ≤ Λ * ∑ m ∈ range (κ 0), oo (66783 / 100000) θ z (m + 1) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [oo_succ]
      have := mul_le_mul_of_nonneg_left (uf_le (hXp i).le hlv hlb) (Real.rpow_nonneg (hXp i).le (-(66783 / 100000)))
      linarith
    have h5 : Xg θ z (κ 0) ^ 2 ≤ (θ / 128) ^ 2 := by have := (hXp (κ 0)).le; gcongr
    have h6 := mul_le_mul_of_nonneg_right h2 h3
    have h7 := mul_le_mul_of_nonneg_left h4 hl0.le
    have h8 : l * ∑ m ∈ range (κ 0), oo (66783 / 100000) θ z (m + 1) ≤ θ ^ 2 * (1 / 32768) := by
      nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 hΛ0
    linarith
  have high : l * ∑ i ∈ Ico (κ M) (2 * W + 1), Xg θ z i ^ (-(66783 / 100000) : ℝ)
      * uf co.length (lvR a co) (a.1 / a.2) (Xg θ z i)
      ≤ Λ * (wM * (l / (1 - θ ^ (-(66783 / 100000) : ℝ)))) := by
    have h1 := tail_high (p := 66783 / 100000) hθ hz kMP
    have hd : 0 < 1 - θ ^ (-(66783 / 100000) : ℝ) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg hθ (show (-(66783 / 100000) : ℝ) < 0 by norm_num)
      linarith
    have h2 : (pt K M).x ≤ Xg θ z (κ M) := by
      rw [← Real.log_le_log_iff (xpos M) (hXp _), hX, ← kx_le hl0]
    have h3 : Xg θ z (κ M) ^ (-(66783 / 100000) : ℝ) ≤ wM :=
      Real.rpow_le_rpow_of_nonpos (xpos M) h2 (by norm_num)
    have h4 : ∑ i ∈ Ico (κ M) (2 * W + 1), Xg θ z i ^ (-(66783 / 100000) : ℝ)
        * uf co.length (lvR a co) (a.1 / a.2) (Xg θ z i)
        ≤ Λ * ∑ m ∈ Ico (κ M) (2 * W + 1), oo (66783 / 100000) θ z (m + 1) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [oo_succ]
      have := mul_le_mul_of_nonneg_left (uf_le (hXp i).le hlv hlb) (Real.rpow_nonneg (hXp i).le (-(66783 / 100000)))
      linarith
    have h5 : ∑ m ∈ Ico (κ M) (2 * W + 1), oo (66783 / 100000) θ z (m + 1)
        ≤ wM / (1 - θ ^ (-(66783 / 100000) : ℝ)) := by
      rw [le_div_iff₀ hd]; linarith
    calc _ ≤ l * (Λ * (wM / (1 - θ ^ (-(66783 / 100000) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) hl0.le
          exact mul_le_mul_of_nonneg_left h5 hΛ0
      _ = _ := by ring
  rw [← sum_range_add_sum_Ico _ kMP, ← sum_range_add_sum_Ico _ k01, mul_add, mul_add]
  have e3 : κ 0 = kx s l (Real.log (pt K 0).x) := rfl
  have e4 : κ M = kx s l (Real.log (pt K M).x) := rfl
  rw [← e3, ← e4] at hb2
  linarith

end Lower.Fix
