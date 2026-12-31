import LeanCertificates.Lower.Modes
import LeanCertificates.Lower.Constants
import LeanCertificates.Lower.Gain

/-! # The jump kernel dominates an independent restart -/

open Finset

namespace Lower

theorem qr_growth {y θ : ℝ} (hy : 0 < y) (hθ : 1 ≤ θ) :
    Real.exp (-(θ * y)) * ((θ * y) ^ 3 / 2) / Hq (θ * y) ^ 2
      ≤ θ ^ (333783 / 100000 : ℝ) * (Real.exp (-y) * (y ^ 3 / 2) / Hq y ^ 2) := by
  set e : ℝ := 333783 / 100000 with he
  have hd : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt
      (fun y => y ^ (-e) * (Real.exp (-y) * (y ^ 3 / 2) / Hq y ^ 2))
      (y ^ (-e) * (Real.exp (-y) * (y ^ 3 / 2) / Hq y ^ 2) / y
        * (3 - y + 2 * y * (1 - y) / (1 - y + y ^ 2 / 2) - e)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    have hH := Hq_pos y
    have d1 := Real.hasDerivAt_rpow_const (x := y) (p := -e) (Or.inl hy0.ne')
    have d2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-y) * -1) y := (hasDerivAt_id y).neg.exp
    have d3 : HasDerivAt (fun y : ℝ => y ^ 3 / 2) (3 * y ^ 2 / 2) y := by
      simpa using ((hasDerivAt_id y).pow 3).div_const 2
    have d4 := (Hq_deriv y).pow 2
    have := d1.mul ((d2.mul d3).div d4 (pow_ne_zero 2 hH.ne'))
    refine this.congr_deriv ?_
    rw [Real.rpow_sub_one hy0.ne']
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
    rw [show 1 - y + y ^ 2 / 2 = Hq y from rfl]
    field_simp
    ring
  have h : AntitoneOn (fun y => y ^ (-e) * (Real.exp (-y) * (y ^ 3 / 2) / Hq y ^ 2)) (Set.Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) fun y hy => ?_
    have hy0 : 0 < y := interior_subset hy
    have hH := Hq_pos y
    have := restart_derivative hy0.le
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    norm_num [pLB, he] at this ⊢; linarith
  have h0 : 0 < θ := by linarith
  have h1 := h (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 (by positivity : 0 < θ * y)) (by nlinarith)
  simp only at h1
  rw [Real.mul_rpow h0.le hy.le, Real.rpow_neg h0.le] at h1
  have h2 : 0 < y ^ (-e) := Real.rpow_pos_of_pos hy _
  have h3 : 0 < θ ^ e := Real.rpow_pos_of_pos h0 _
  refine le_of_mul_le_mul_left ?_ h2
  have h4 := mul_le_mul_of_nonneg_left h1 h3.le
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · field_simp
  · ring

/-- The derivative of `rq` in logarithmic scale grows at most like `x ^ e`, `e = 3.33783`. -/
theorem rq_anti {θ : ℝ} (hθ : 1 ≤ θ) :
    AntitoneOn (fun y => rq (θ * y) - θ ^ (333783 / 100000 : ℝ) * rq y) (Set.Ioi 0) := by
  have h0 : 0 < θ := by linarith
  have hd : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt
      (fun y => rq (θ * y) - θ ^ (333783 / 100000 : ℝ) * rq y)
      (Real.exp (-(θ * y)) * ((θ * y) ^ 2 / 2) / Hq (θ * y) ^ 2 * θ
        - θ ^ (333783 / 100000 : ℝ) * (Real.exp (-y) * (y ^ 2 / 2) / Hq y ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun y => θ * y) θ y := by simpa using (hasDerivAt_id y).const_mul θ
    exact ((rq_deriv (θ * y)).comp y h1).sub ((rq_deriv y).const_mul _)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) fun y hy => ?_
  have hy0 : 0 < y := interior_subset hy
  have g := qr_growth hy0 hθ
  have hH := Hq_pos y; have hH' := Hq_pos (θ * y)
  refine le_of_mul_le_mul_left ?_ hy0
  refine le_trans (le_of_eq ?_) ((sub_nonpos.2 g).trans (le_of_eq (mul_zero y).symm))
  field_simp

theorem rq_diff {x θ : ℝ} (hx : 0 < x) (hθ : 1 ≤ θ) :
    rq (θ * x) - rq x ≤ θ ^ (333783 / 100000 : ℝ) * (rq x - rq (x / θ)) := by
  have h0 : 0 < θ := by linarith
  have := rq_anti hθ (Set.mem_Ioi.2 (by positivity : 0 < x / θ)) (Set.mem_Ioi.2 hx) (div_le_self hx.le hθ)
  simp only at this
  rw [mul_div_cancel₀ x h0.ne'] at this
  linarith

theorem rq_growth' {x θ : ℝ} (hx : 0 < x) (hθ : 1 ≤ θ) :
    rq (θ * x) ≤ θ ^ (333783 / 100000 : ℝ) * rq x := by
  have h0 : 0 < θ := by linarith
  have lim : Filter.Tendsto (fun e : ℝ => (θ * e) ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Continuous fun e : ℝ => (θ * e) ^ 3 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto lim (b := rq (θ * x) - θ ^ (333783 / 100000 : ℝ) * rq x) (by
    filter_upwards [Ioo_mem_nhdsGT hx] with e he
    have h1 := rq_anti hθ (Set.mem_Ioi.2 he.1) (Set.mem_Ioi.2 hx) he.2.le
    simp only at h1
    have h2 := rq_le_cube (x := θ * e) (by have := he.1; positivity)
    have h3 := rq_nonneg he.1.le
    have : 0 ≤ θ ^ (333783 / 100000 : ℝ) * rq e := by positivity
    linarith)
  linarith

section
variable {p θ z : ℝ} {P : ℕ}

/-- The restart density without the boundary term. -/
noncomputable def fo (p θ z : ℝ) (n : ℕ) : ℝ := oo p θ z (n + 1) - (θ⁻¹ ^ 3) ^ (n + 1) * oo p θ z 0

theorem fo_eq (hθ : 1 < θ) (hz : 0 < z) (hP : 0 < P) (n : ℕ) :
    ∑ k ∈ range (n + 1), ff p θ z P k * yy p θ z P (n - k) = fo p θ z n :=
  conv_y (ff_zero hθ hz hP) n

theorem Gt_eq (hθ : 1 < θ) (hz : 0 < z) (n : ℕ) : Gt (fo p θ z) (θ ^ p) n
    = Xg θ z n ^ (-p) * (rq (Xg θ z n) - rq (Xg θ z n / θ))
      + (θ⁻¹ ^ 3) ^ n * (oo p θ z 0 * ((θ ^ p)⁻¹ - θ⁻¹ ^ 3)) := by
  have h0 : 0 < θ := by linarith
  have ht : 0 < θ ^ p := Real.rpow_pos_of_pos h0 _
  have key : ∀ n, oo p θ z n / θ ^ p = Xg θ z n ^ (-p) * rq (Xg θ z n / θ) := by
    intro n
    have e : Xg θ z n / θ = z * θ ^ n := by unfold Xg; rw [pow_succ]; field_simp
    have e2 : Xg θ z n = θ * (z * θ ^ n) := by unfold Xg; rw [pow_succ]; ring
    rw [e, e2, Real.mul_rpow h0.le (by positivity), Real.rpow_neg h0.le]
    unfold oo ph; field_simp
  cases n with
  | zero =>
    have := key 0
    simp only [Gt, fo, zero_add, pow_one, pow_zero, one_mul]
    rw [mul_sub, ← this, oo_succ]; field_simp; ring
  | succ n =>
    have := key (n + 1)
    simp only [Gt, fo]
    rw [mul_sub, ← this, oo_succ (i := n + 1)]
    generalize θ⁻¹ ^ 3 = q
    field_simp; ring

theorem rq_div_le (hθ : 1 < θ) {x : ℝ} (hx : 0 < x) : rq (x / θ) ≤ rq x :=
  rq_mono (div_le_self hx.le hθ.le)

/-- The two hypotheses on the increments. -/
theorem Gt_props (hθ : 1 < θ) (hz : 0 < z) (n : ℕ) :
    0 ≤ Gt (fo (66783 / 100000) θ z) (θ ^ (66783 / 100000 : ℝ)) n ∧
    (θ ^ (267 / 100 : ℝ))⁻¹ * Gt (fo (66783 / 100000) θ z) (θ ^ (66783 / 100000 : ℝ)) (n + 1)
      ≤ Gt (fo (66783 / 100000) θ z) (θ ^ (66783 / 100000 : ℝ)) n ∧
    Gt (fo (66783 / 100000) θ z) (θ ^ (66783 / 100000 : ℝ)) n ≤ oo (66783 / 100000) θ z (n + 1) := by
  have h0 : 0 < θ := by linarith
  set p : ℝ := 66783 / 100000 with hp
  have hq := params (p := p) (by norm_num [hp]) (by norm_num [hp]) hθ
  have ht : 0 < θ ^ p := by linarith [hq.2.2.1]
  have hx := Xg_pos hθ hz n
  have hxp : 0 < Xg θ z n ^ (-p) := Real.rpow_pos_of_pos hx _
  have ho := oo_pos (p := p) hθ hz 0
  have hg : 0 ≤ rq (Xg θ z n) - rq (Xg θ z n / θ) := sub_nonneg.2 (rq_div_le hθ hx)
  have hc : 0 ≤ oo p θ z 0 * ((θ ^ p)⁻¹ - θ⁻¹ ^ 3) := by
    refine mul_nonneg ho.le (sub_nonneg.2 ?_)
    rw [← one_div (θ ^ p), le_div_iff₀ ht]; exact hq.1.le
  have hm : (θ ^ (267 / 100 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hθ.le (by norm_num))
  have hm0 : 0 < (θ ^ (267 / 100 : ℝ))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos h0 _)
  have hu1 : θ⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hθ.le)
  refine ⟨?_, ?_, ?_⟩
  · rw [Gt_eq hθ hz]; positivity
  · rw [Gt_eq hθ hz, Gt_eq hθ hz, mul_add]
    refine add_le_add ?_ ?_
    · have e1 : Xg θ z (n + 1) = θ * Xg θ z n := by unfold Xg; ring
      rw [e1, mul_div_cancel_left₀ _ h0.ne', Real.mul_rpow h0.le hx.le]
      have := rq_diff hx hθ.le
      have e2 : (θ ^ (267 / 100 : ℝ))⁻¹ * θ ^ (-p) * θ ^ (333783 / 100000 : ℝ) = 1 := by
        rw [← Real.rpow_neg h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num [hp]
      have hpp : 0 < θ ^ (-p) := Real.rpow_pos_of_pos h0 _
      calc _ = (θ ^ (267 / 100 : ℝ))⁻¹ * θ ^ (-p) * Xg θ z n ^ (-p)
              * (rq (θ * Xg θ z n) - rq (Xg θ z n)) := by ring
        _ ≤ (θ ^ (267 / 100 : ℝ))⁻¹ * θ ^ (-p) * Xg θ z n ^ (-p)
              * (θ ^ (333783 / 100000 : ℝ) * (rq (Xg θ z n) - rq (Xg θ z n / θ))) := by gcongr
        _ = (θ ^ (267 / 100 : ℝ))⁻¹ * θ ^ (-p) * θ ^ (333783 / 100000 : ℝ)
              * (Xg θ z n ^ (-p) * (rq (Xg θ z n) - rq (Xg θ z n / θ))) := by ring
        _ = _ := by rw [e2, one_mul]
    · have h1 : (θ⁻¹ ^ 3) ^ (n + 1) ≤ (θ⁻¹ ^ 3) ^ n := pow_le_pow_of_le_one (by positivity) hu1 (by omega)
      calc _ ≤ 1 * ((θ⁻¹ ^ 3) ^ n * (oo p θ z 0 * ((θ ^ p)⁻¹ - θ⁻¹ ^ 3))) := by gcongr
        _ = _ := one_mul _
  · have hle : (θ⁻¹ ^ 3) ^ n * oo p θ z 0 ≤ oo p θ z n := by
      have h1 := oo_down_iter (p := p) hθ hz n 0
      rw [zero_add] at h1
      calc _ ≤ (θ⁻¹ ^ 3) ^ n * ((θ ^ p) ^ n * oo p θ z n) := by gcongr
        _ = (θ⁻¹ ^ 3 * θ ^ p) ^ n * oo p θ z n := by rw [mul_pow]; ring
        _ ≤ 1 * oo p θ z n := by
          gcongr
          · exact (oo_pos hθ hz n).le
          · exact pow_le_one₀ (by positivity) hq.1.le
        _ = _ := one_mul _
    have hle2 := mul_le_mul_of_nonneg_right hle (inv_nonneg.2 ht.le)
    have hnn : 0 ≤ (θ⁻¹ ^ 3) ^ (n + 1) * oo p θ z 0 := by positivity
    cases n with
    | zero => simp only [Gt, fo]; simpa using hnn
    | succ n =>
      simp only [Gt, fo]
      have : (oo p θ z (n + 1) - (θ⁻¹ ^ 3) ^ (n + 1) * oo p θ z 0) / θ ^ p
        = oo p θ z (n + 1) * (θ ^ p)⁻¹ - (θ⁻¹ ^ 3) ^ (n + 1) * oo p θ z 0 * (θ ^ p)⁻¹ := by
        rw [div_eq_mul_inv]; ring
      rw [this]; linarith

set_option maxHeartbeats 1600000 in
/-- For one mode: a delay of the restart law dominates the restart density. -/
theorem mode_ge (hθ : 1 < θ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ n₀ : ℕ, ∀ z : ℝ, 0 < z → ∀ P : ℕ, 0 < P →
    ∀ n, n₀ ≤ n → ∀ j : ℕ, ∀ l : ℝ, 0 ≤ l →
      l * Bt (ff (66783 / 100000) θ z P) (θ ^ (66783 / 100000 : ℝ))
          * (1 - θ⁻¹ ^ (j + 3) * θ ^ (66783 / 100000 : ℝ))
        ≤ (1 - θ⁻¹ ^ (j + 3)) * FF (66783 / 100000) θ z P →
      l * Bt (ff (66783 / 100000) θ z P) (θ ^ (267 / 100 : ℝ))⁻¹
          * (1 - θ⁻¹ ^ (j + 3) * (θ ^ (267 / 100 : ℝ))⁻¹)
        ≤ (1 - θ⁻¹ ^ (j + 3)) * (1 - 2 * δ) * FF (66783 / 100000) θ z P →
      (l * (1 - δ) - δ) * oo (66783 / 100000) θ z (n + 1)
        ≤ Ed (θ⁻¹ ^ (j + 3)) (yy (66783 / 100000) θ z P) n * FF (66783 / 100000) θ z P := by
  have h0 : 0 < θ := by linarith
  set p : ℝ := 66783 / 100000 with hp
  have hp0 : 0 < p := by norm_num [hp]
  have hp1 : p < 1 := by norm_num [hp]
  obtain ⟨q1, q2, q3, q4⟩ := params hp0 hp1 hθ
  set t := θ ^ p with ht'
  set s := (θ ^ (267 / 100 : ℝ))⁻¹ with hs'
  have ht : 0 < t := by linarith
  have hs : 0 < s := inv_pos.2 (Real.rpow_pos_of_pos h0 _)
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hθ (by norm_num))
  have hst : s < t := by linarith
  have hr : s / t < 1 := (div_lt_one ht).2 hst
  have hr0 : 0 < s / t := by positivity
  set u := θ⁻¹ with hu'
  have hu : 0 < u := by positivity
  have hu1 : u < 1 := inv_lt_one_of_one_lt₀ hθ
  have hu2 : u ^ 2 < 1 := pow_lt_one₀ hu.le hu1 (by norm_num)
  have hu3 : u ^ 3 < 1 := pow_lt_one₀ hu.le hu1 (by norm_num)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ hr
  have hKδ : (s / t) ^ (K + 1) ≤ δ := (pow_le_pow_of_le_one hr0.le hr.le (by omega)).trans hK.le
  -- the two geometric errors
  have T1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2) * (u ^ 2) ^ n) Filter.atTop (nhds 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg u) hu2
    have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg u) hu2).const_mul 2
    simpa [add_mul] using a.add b
  set M := (K : ℝ) * (u ^ 2)⁻¹ ^ K / ((1 - u ^ 3) * (1 - s / t)) with hM
  have hM0 : 0 ≤ M := by
    have : 0 < 1 - u ^ 3 := by linarith
    have : 0 < 1 - s / t := by linarith
    positivity
  have T2 : Filter.Tendsto (fun n : ℕ => M * (u ^ 2) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg u) hu2).const_mul M
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (T1.eventually_lt_const hδ)
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (T2.eventually_lt_const hδ)
  refine ⟨max K (max n₁ n₂), fun z hz P hP n hn j l hl c1 c2 => ?_⟩
  have hnK : K ≤ n := (le_max_left _ _).trans hn
  have e1 := hn₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have e2 := hn₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hF := FF_pos (p := p) hθ hz hP
  set F := FF p θ z P
  set a := u ^ (j + 3) with ha'
  have ha : 0 < a := by positivity
  have hau : a ≤ u ^ 3 := pow_le_pow_of_le_one hu.le hu1.le (by omega)
  have ha1 : a < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hat : a * t ≤ u ^ 2 := (mul_le_mul_of_nonneg_right hau ht.le).trans q2
  have hut : 0 < u ^ 3 * t := by positivity
  set O := oo p θ z (n + 1) with hO'
  have hO : 0 < O := oo_pos hθ hz _
  have ho0 := oo_pos (p := p) hθ hz 0
  -- boundary term
  have b1 : (u ^ 3) ^ (n + 1) * oo p θ z 0 ≤ (u ^ 2) ^ (n + 1) * O := by
    have h1 := oo_down_iter (p := p) hθ hz (n + 1) 0
    rw [zero_add] at h1
    calc _ ≤ (u ^ 3) ^ (n + 1) * (t ^ (n + 1) * O) := by gcongr
      _ = (u ^ 3 * t) ^ (n + 1) * O := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have b0 : 0 ≤ (u ^ 3) ^ (n + 1) * oo p θ z 0 := by positivity
  have hfo : fo p θ z n ≤ O := by unfold fo; linarith
  have hp2 : 0 ≤ (u ^ 2) ^ n := by positivity
  have hp3 : (u ^ 2) ^ (n + 1) ≤ (u ^ 2) ^ n := pow_le_pow_of_le_one (by positivity) hu2.le (by omega)
  have b2 : ((n : ℝ) + 2) * (u ^ 2) ^ (n + 1) ≤ δ :=
    (mul_le_mul_of_nonneg_left hp3 (by positivity)).trans e1.le
  have hfo2 : (1 - δ) * O ≤ fo p θ z n := by
    have : (u ^ 2) ^ (n + 1) ≤ δ := by
      have : 0 ≤ ((n : ℝ) + 1) * (u ^ 2) ^ (n + 1) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right this hO.le
    unfold fo; linarith
  have hoos : ∀ m, s * oo p θ z (m + 1 + 1) ≤ oo p θ z (m + 1) := by
    intro m
    have hx := Xg_pos hθ hz m
    have e1 : Xg θ z (m + 1) = θ * Xg θ z m := by unfold Xg; ring
    rw [oo_succ, oo_succ, e1, Real.mul_rpow h0.le hx.le]
    have hxp : 0 < Xg θ z m ^ (-p) := Real.rpow_pos_of_pos hx _
    have hpp : 0 < θ ^ (-p) := Real.rpow_pos_of_pos h0 _
    have e2 : s * θ ^ (-p) * θ ^ (333783 / 100000 : ℝ) = 1 := by
      rw [hs', ← Real.rpow_neg h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num [hp]
    calc _ = s * θ ^ (-p) * Xg θ z m ^ (-p) * rq (θ * Xg θ z m) := by ring
      _ ≤ s * θ ^ (-p) * Xg θ z m ^ (-p) * (θ ^ (333783 / 100000 : ℝ) * rq (Xg θ z m)) := by
          gcongr; exact rq_growth' hx hθ.le
      _ = s * θ ^ (-p) * θ ^ (333783 / 100000 : ℝ) * (Xg θ z m ^ (-p) * rq (Xg θ z m)) := by ring
      _ = _ := by rw [e2, one_mul]
  have hgr : (1 - a) * (1 - δ) * fo p θ z n ≤ (1 - a * s) * Ed a (fo p θ z) n := by
    have h1 := Ed_growth (f := fun m => oo p θ z (m + 1)) ha ha1 hs (by nlinarith) hoos n
    have h2 : Ed a (fun m => oo p θ z (m + 1)) n - (1 - a) * ((n + 1) * ((u ^ 3) ^ (n + 1) * oo p θ z 0))
        ≤ Ed a (fo p θ z) n := by
      have : (1 - a) * ((n + 1) * ((u ^ 3) ^ (n + 1) * oo p θ z 0))
          = ∑ k ∈ range (n + 1), (1 - a) * ((u ^ 3) ^ (n + 1) * oo p θ z 0) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      rw [this, Ed, Ed, ← sum_sub_distrib]
      refine sum_le_sum fun k hk => ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have h3 : a ^ k * (u ^ 3) ^ (n - k + 1) ≤ (u ^ 3) ^ (n + 1) := by
        calc _ ≤ (u ^ 3) ^ k * (u ^ 3) ^ (n - k + 1) := by gcongr
          _ = _ := by rw [← pow_add]; congr 1; omega
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 ho0.le) h1a.le
      simp only [fo]; linarith
    have h3 : (a * s) ^ (n + 1) ≤ (u ^ 2) ^ (n + 1) := by
      refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hst.le ha.le).trans hat) _
    have has0 : 0 < 1 - a * s := by nlinarith
    have has1 : 1 - a * s ≤ 1 := by nlinarith [mul_pos ha hs]
    have h4 := mul_le_mul_of_nonneg_left h2 has0.le
    have h5 : (1 - a * s) * ((1 - a) * ((n + 1) * ((u ^ 3) ^ (n + 1) * oo p θ z 0)))
        ≤ 1 * ((1 - a) * ((n + 1) * ((u ^ 2) ^ (n + 1) * O))) := by gcongr
    have h6 := mul_le_mul_of_nonneg_right b2 (mul_nonneg h1a.le hO.le)
    have h7 := mul_le_mul_of_nonneg_right h3 (mul_nonneg h1a.le hO.le)
    have h8 : (1 - a) * (1 - δ) * fo p θ z n ≤ (1 - a) * (1 - δ) * O := by
      have : 0 ≤ 1 - δ := by linarith
      gcongr
    beta_reduce at h1
    linarith
  have hS : Summable fun k => ff p θ z P k * t ^ k := by
    have hd : 0 < 1 - u ^ 3 * t := by linarith
    refine (Bt_le (J := 0) (γ := fun _ => 0) (γ' := 1 / (1 - u ^ 3 * t)) hθ hz hP ht q1 (by simp)
      fun j _ => ?_).1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]
    have h1 : θ⁻¹ ^ (j + 3) ≤ u ^ 3 := pow_le_pow_of_le_one hu.le hu1.le (by omega)
    have h2 : 0 < θ⁻¹ ^ (j + 3) := by positivity
    have h3 : θ⁻¹ ^ (j + 3) * t ≤ u ^ 3 * t := by gcongr
    nlinarith
  have hG := fun n => Gt_props hθ hz n
  have hf0 : ∀ n, 0 ≤ fo p θ z n := fun n => by
    induction n with
    | zero => exact (hG 0).1
    | succ n ih =>
      have h1 := (hG (n + 1)).1
      simp only [Gt] at h1
      have : 0 ≤ fo p θ z n / θ ^ p := div_nonneg ih ht.le
      linarith
  have main := delay_ge (B := ff p θ z P) (f := fo p θ z) (s := s) (t := t) (y := yy p θ z P)
    (α := l / F) (a := a) (δ := δ) (K := K) (n := n) (ff_pos hθ hz hP) (ff_logconvex hθ hz hP) ht hS
    (fo_eq hθ hz hP) hf0 hs hst (fun n => (hG n).1) (fun n => (hG n).2.1) ha ha1
    (by linarith) hnK hKδ hgr
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hF]; exact c1)
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hF]; exact c2)
  have hB0 : (1 - u ^ 3) * F ≤ ff p θ z P 0 := by
    have := le_ff_sum (p := p) (P := P) hθ hz 1
    rwa [sum_range_one, pow_one] at this
  have h13 : 0 < 1 - u ^ 3 := by linarith
  have h1s : 0 < 1 - s / t := by linarith
  have he : ∑ m ∈ range K, (1 - a) * a ^ (n - m) * Gt (fo p θ z) t m
      ≤ K * ((u ^ 2)⁻¹ ^ K * (u ^ 2) ^ n * O) := by
    rw [← nsmul_eq_mul, ← card_range K, ← sum_const, card_range]
    refine sum_le_sum fun m hm => ?_
    have hm' : m < K := mem_range.1 hm
    have h1 : Gt (fo p θ z) t m ≤ t ^ (n - m) * O := by
      refine (hG m).2.2.trans ?_
      have := oo_down_iter (p := p) hθ hz (n - m) (m + 1)
      rwa [show m + 1 + (n - m) = n + 1 by omega] at this
    calc _ ≤ (1 - a) * a ^ (n - m) * (t ^ (n - m) * O) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 * a ^ (n - m) * (t ^ (n - m) * O) := by gcongr; linarith
      _ = (a * t) ^ (n - m) * O := by rw [mul_pow]; ring
      _ ≤ (u ^ 2) ^ (n - m) * O := by gcongr
      _ ≤ (u ^ 2) ^ (n - K) * O := by
          gcongr ?_ * O
          exact pow_le_pow_of_le_one (by positivity) hu2.le (by omega)
      _ = _ := by
          have : (u ^ 2) ^ n = (u ^ 2) ^ (n - K) * (u ^ 2) ^ K := by rw [← pow_add]; congr 1; omega
          have hk2 : (u ^ 2)⁻¹ ^ K * (u ^ 2) ^ K = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
          rw [this]; linear_combination -((u ^ 2) ^ (n - K) * O) * hk2
  have hfin : (∑ m ∈ range K, (1 - a) * a ^ (n - m) * Gt (fo p θ z) t m)
      / (ff p θ z P 0 * (1 - s / t)) * F ≤ δ * O := by
    have hb := ff_pos (p := p) hθ hz hP 0
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ K * ((u ^ 2)⁻¹ ^ K * (u ^ 2) ^ n * O) * F := by gcongr
      _ = M * (u ^ 2) ^ n * O * ((1 - u ^ 3) * F * (1 - s / t)) := by rw [hM]; field_simp
      _ ≤ δ * O * (ff p θ z P 0 * (1 - s / t)) := by gcongr
  have h1 := mul_le_mul_of_nonneg_right main hF.le
  rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hF.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left hfo2 hl
  linarith

end
end Lower
