import LeanCertificates.Lower.Renewal
import LeanCertificates.Lower.Masses

/-!
# The restart law on a geometric grid

The scaled rates are `X m = z₀ θ^(m+1)`, with weights `X^(-p)`. The restart law `yy` solves a renewal
equation, which makes these weights invariant at a step of size one. All comparison constants are
uniform in the mesh `θ`.
-/

open Finset PowerSeries

namespace Lower

noncomputable def ph (p x : ℝ) : ℝ := x ^ (-p) * rq x

theorem ph_pos {p x : ℝ} (hx : 0 < x) : 0 < ph p x := mul_pos (Real.rpow_pos_of_pos hx _) (rq_pos hx)

theorem ph_up {p x θ : ℝ} (hp : 0 ≤ p) (hx : 0 < x) (hθ : 1 ≤ θ) : θ⁻¹ ^ 6 * ph p (θ * x) ≤ ph p x := by
  have hθ0 : 0 < θ := by linarith
  have h1 := rq_growth hx hθ
  have h2 : (θ * x) ^ (-p) ≤ x ^ (-p) := Real.rpow_le_rpow_of_nonpos hx (by nlinarith) (by linarith)
  have h3 := rq_nonneg (by positivity : 0 ≤ θ * x)
  unfold ph
  calc θ⁻¹ ^ 6 * ((θ * x) ^ (-p) * rq (θ * x)) ≤ θ⁻¹ ^ 6 * (x ^ (-p) * (θ ^ 6 * rq x)) := by gcongr
    _ = x ^ (-p) * rq x := by field_simp

theorem ph_down {p x θ : ℝ} (hx : 0 < x) (hθ : 1 ≤ θ) : ph p x ≤ θ ^ p * ph p (θ * x) := by
  have hθ0 : 0 < θ := by linarith
  have h1 : rq x ≤ rq (θ * x) := rq_mono (by nlinarith)
  unfold ph
  rw [Real.mul_rpow hθ0.le hx.le, Real.rpow_neg hθ0.le p]
  have h2 : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx _
  have h3 : 0 < θ ^ p := Real.rpow_pos_of_pos hθ0 _
  calc x ^ (-p) * rq x ≤ x ^ (-p) * rq (θ * x) := by gcongr
    _ = _ := by field_simp

/-- Crossing mass with overshoot fraction in `[u^(k+1), u^k)`. -/
noncomputable def Mk (u x : ℝ) (k : ℕ) : ℝ := Ph x (x * u ^ k) - Ph x (x * u ^ (k + 1))

section
variable {u x : ℝ}

theorem Mk_nonneg (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ Mk u x k :=
  sub_nonneg.2 (Ph_mono x (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu1 (by omega)) hx))

theorem Mk_succ (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (k : ℕ) : Mk u x (k + 1) ≤ u ^ 3 * Mk u x k := by
  have := mass_shrink (x := x) (a := x * u ^ (k + 1)) (b := x * u ^ k) hu hu1 (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu1 (by omega)) hx)
  unfold Mk
  rwa [show u * (x * u ^ k) = x * u ^ (k + 1) by ring,
    show u * (x * u ^ (k + 1)) = x * u ^ (k + 1 + 1) by ring] at this

theorem Mk_sum (K : ℕ) : ∑ k ∈ range K, Mk u x k = Ph x x - Ph x (x * u ^ K) := by
  unfold Mk
  rw [sum_range_sub' (fun k => Ph x (x * u ^ k))]; simp

theorem Mk_sum_le (hu : 0 ≤ u) (hx : 0 ≤ x) (K : ℕ) : ∑ k ∈ range K, Mk u x k ≤ Hq x * rq x := by
  rw [Mk_sum, Hq_mul_rq]
  linarith [Ph_mono x (by positivity : 0 ≤ x * u ^ K)]

theorem le_Mk_sum (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (K : ℕ) :
    (1 - (u ^ 3) ^ K) * (Hq x * rq x) ≤ ∑ k ∈ range K, Mk u x k := by
  rw [Mk_sum, Hq_mul_rq]
  have := mass_shrink (x := x) (a := 0) (b := x) (pow_nonneg hu K) (pow_le_one₀ hu hu1) le_rfl hx
  rw [mul_zero, mul_comm (u ^ K) x, ← pow_mul, mul_comm K 3, pow_mul] at this
  linarith

theorem Mk_zero_pos (hu : 0 ≤ u) (hu1 : u < 1) (hx : 0 < x) : 0 < Mk u x 0 := by
  have h := le_Mk_sum hu hu1.le hx.le 1
  rw [sum_range_one, pow_one] at h
  refine lt_of_lt_of_le ?_ h
  have := pow_lt_one₀ hu hu1 (by norm_num : 3 ≠ 0)
  have := rq_pos hx
  have := Hq_pos x
  have : 0 < 1 - u ^ 3 := by linarith
  positivity

end

/-- Weighted sums of geometrically decreasing sequences. -/
theorem weighted_le {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (K : ℕ) : ∀ M : ℕ → ℝ, (∀ k, 0 ≤ M k) →
    (∀ k, M (k + 1) ≤ u ^ 3 * M k) →
    (1 - u ^ 2) * ∑ k ∈ range K, M k * u⁻¹ ^ k ≤ (1 - u ^ 3) * ∑ k ∈ range K, M k := by
  induction K with
  | zero => intro M _ _; simp
  | succ K ih =>
    intro M h0 h1
    have h2 := ih (fun k => M (k + 1)) (fun k => h0 _) (fun k => h1 _)
    rw [sum_range_succ', sum_range_succ', pow_zero, mul_one]
    have e : ∑ k ∈ range K, M (k + 1) * u⁻¹ ^ (k + 1) = u⁻¹ * ∑ k ∈ range K, M (k + 1) * u⁻¹ ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
    have h3 : (1 - u ^ 3) * ∑ k ∈ range K, M (k + 1) ≤ u ^ 3 * M 0 := by
      have h4 : ∀ k, M k ≤ (u ^ 3) ^ k * M 0 := by
        intro k; induction k with
        | zero => simp
        | succ k ih2 =>
          calc _ ≤ u ^ 3 * M k := h1 k
            _ ≤ u ^ 3 * ((u ^ 3) ^ k * M 0) := by gcongr
            _ = _ := by rw [pow_succ]; ring
      have h5 : ∑ k ∈ range K, M (k + 1) ≤ (∑ k ∈ range K, (u ^ 3) ^ k) * (u ^ 3 * M 0) := by
        rw [sum_mul]
        exact sum_le_sum fun k _ => (h4 (k + 1)).trans (by rw [pow_succ]; apply le_of_eq; ring)
      have h6 : (∑ k ∈ range K, (u ^ 3) ^ k) * (1 - u ^ 3) = 1 - (u ^ 3) ^ K := geom_sum_mul_neg _ _
      have h7 : 0 ≤ 1 - u ^ 3 := by have := pow_le_one₀ hu.le hu1.le (n := 3); linarith
      have h8 : 0 ≤ u ^ 3 * M 0 := mul_nonneg (by positivity) (h0 0)
      calc _ ≤ (1 - u ^ 3) * ((∑ k ∈ range K, (u ^ 3) ^ k) * (u ^ 3 * M 0)) := by gcongr
        _ = (1 - (u ^ 3) ^ K) * (u ^ 3 * M 0) := by rw [← h6]; ring
        _ ≤ 1 * (u ^ 3 * M 0) := by
          refine mul_le_mul_of_nonneg_right ?_ h8
          linarith [pow_nonneg (pow_nonneg hu.le 3) K]
        _ = _ := one_mul _
    rw [e]
    set A := ∑ k ∈ range K, M (k + 1) * u⁻¹ ^ k
    set B := ∑ k ∈ range K, M (k + 1)
    have h9 : (1 - u ^ 2) * (u⁻¹ * A) ≤ u⁻¹ * ((1 - u ^ 3) * B) := by
      calc _ = u⁻¹ * ((1 - u ^ 2) * A) := by ring
        _ ≤ _ := by gcongr
    have h10 : (u⁻¹ - 1) * ((1 - u ^ 3) * B) ≤ (u⁻¹ - 1) * (u ^ 3 * M 0) := by
      refine mul_le_mul_of_nonneg_left h3 ?_
      have := (one_lt_inv₀ hu).2 hu1; linarith
    have h11 : (u⁻¹ - 1) * (u ^ 3 * M 0) = (u ^ 2 - u ^ 3) * M 0 := by field_simp
    nlinarith

section Law
variable (p θ z : ℝ) (P : ℕ)

noncomputable def Xg (m : ℕ) : ℝ := z * θ ^ (m + 1)
noncomputable def ff (k : ℕ) : ℝ := ∑ i ∈ range P, Xg θ z i ^ (-p) / Hq (Xg θ z i) * Mk θ⁻¹ (Xg θ z i) k
noncomputable def oo (m : ℕ) : ℝ := ph p (z * θ ^ m)
noncomputable def FF : ℝ := ∑ i ∈ range P, oo p θ z (i + 1)
noncomputable def yy (m : ℕ) : ℝ := coeff m (yS (ff p θ z P) (oo p θ z) (θ⁻¹ ^ 3))
/-- Jump kernel from `X i` to `X n`, relative to `H`. -/
noncomputable def kap (i n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i) * yy p θ z P (n - k)

variable {p θ z P} (hp : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) (hz : 0 < z) (hP : 0 < P)
include hθ hz

theorem Xg_pos (m : ℕ) : 0 < Xg θ z m := by have : 0 < θ := by linarith
                                            unfold Xg; positivity

theorem oo_pos (m : ℕ) : 0 < oo p θ z m := ph_pos (by have : 0 < θ := by linarith
                                                      positivity)

omit hθ hz in
theorem oo_succ (i : ℕ) : oo p θ z (i + 1) = Xg θ z i ^ (-p) * rq (Xg θ z i) := rfl

theorem ff_term (i k : ℕ) : 0 ≤ Xg θ z i ^ (-p) / Hq (Xg θ z i) * Mk θ⁻¹ (Xg θ z i) k := by
  have h1 := Xg_pos hθ hz i
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg h1.le _) (Hq_pos _).le)
    (Mk_nonneg (by positivity) (inv_le_one_of_one_le₀ hθ.le) h1.le k)

theorem ff_nonneg (k : ℕ) : 0 ≤ ff p θ z P k := sum_nonneg fun i _ => ff_term hθ hz i k

include hP in
theorem ff_zero : 0 < ff p θ z P 0 := by
  refine sum_pos (fun i _ => ?_) ⟨0, by simpa using hP⟩
  have h1 := Xg_pos hθ hz i
  exact mul_pos (div_pos (Real.rpow_pos_of_pos h1 _) (Hq_pos _))
    (Mk_zero_pos (by positivity) (inv_lt_one_of_one_lt₀ hθ) h1)

theorem ff_succ (k : ℕ) : ff p θ z P (k + 1) ≤ θ⁻¹ ^ 3 * ff p θ z P k := by
  rw [ff, ff, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := Xg_pos hθ hz i
  have h2 : 0 ≤ Xg θ z i ^ (-p) / Hq (Xg θ z i) := div_nonneg (Real.rpow_nonneg h1.le _) (Hq_pos _).le
  have := mul_le_mul_of_nonneg_left (Mk_succ (by positivity) (inv_le_one_of_one_le₀ hθ.le) h1.le k
    : Mk θ⁻¹ (Xg θ z i) (k + 1) ≤ _) h2
  linarith

omit hθ hz in
theorem ff_sum (K : ℕ) : ∑ k ∈ range K, ff p θ z P k
    = ∑ i ∈ range P, Xg θ z i ^ (-p) / Hq (Xg θ z i) * ∑ k ∈ range K, Mk θ⁻¹ (Xg θ z i) k := by
  unfold ff
  rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [mul_sum]

theorem ff_sum_le (K : ℕ) : ∑ k ∈ range K, ff p θ z P k ≤ FF p θ z P := by
  rw [ff_sum, FF]
  refine sum_le_sum fun i _ => ?_
  have h1 := Xg_pos hθ hz i
  have hH := Hq_pos (Xg θ z i)
  have h2 : 0 ≤ Xg θ z i ^ (-p) / Hq (Xg θ z i) := div_nonneg (Real.rpow_nonneg h1.le _) hH.le
  refine (mul_le_mul_of_nonneg_left (Mk_sum_le (by positivity) h1.le K) h2).trans (le_of_eq ?_)
  rw [oo_succ]; field_simp

theorem le_ff_sum (K : ℕ) : (1 - (θ⁻¹ ^ 3) ^ K) * FF p θ z P ≤ ∑ k ∈ range K, ff p θ z P k := by
  rw [ff_sum, FF, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := Xg_pos hθ hz i
  have hH := Hq_pos (Xg θ z i)
  have h2 : 0 ≤ Xg θ z i ^ (-p) / Hq (Xg θ z i) := div_nonneg (Real.rpow_nonneg h1.le _) hH.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_Mk_sum (by positivity) (inv_le_one_of_one_le₀ hθ.le) h1.le K) h2)
  rw [oo_succ]; field_simp

include hP in
theorem FF_pos : 0 < FF p θ z P := sum_pos (fun i _ => oo_pos hθ hz _) ⟨0, by simpa using hP⟩

include hP in
/-- Invariance, up to a boundary term. -/
theorem kap_inv (n : ℕ) : ∑ i ∈ range P, Xg θ z i ^ (-p) * kap p θ z P i n
    = oo p θ z (n + 1) - (θ⁻¹ ^ 3) ^ (n + 1) * oo p θ z 0 := by
  rw [← conv_y (ff_zero hθ hz hP) n]
  simp only [kap, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [ff, sum_mul]
  exact sum_congr rfl fun i _ => by rw [yy]; ring

omit hz in
include hp hp1 in
theorem params : θ⁻¹ ^ 3 * θ ^ p < 1 ∧ θ⁻¹ ^ 3 * θ ^ p ≤ θ⁻¹ ^ 2 ∧ 1 ≤ θ ^ p ∧ θ ^ p ≤ θ := by
  have h0 : 0 < θ := by linarith
  have h1 : θ ^ p ≤ θ := by
    calc θ ^ p ≤ θ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hθ.le hp1.le
      _ = θ := Real.rpow_one θ
  have h2 : θ⁻¹ ^ 3 * θ ^ p ≤ θ⁻¹ ^ 2 := by
    calc _ ≤ θ⁻¹ ^ 3 * θ := by gcongr
      _ = _ := by field_simp
  exact ⟨h2.trans_lt (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hθ) (by norm_num)), h2,
    Real.one_le_rpow hθ.le hp.le, h1⟩

theorem oo_down (m : ℕ) : oo p θ z m ≤ θ ^ p * oo p θ z (m + 1) := by
  have h0 : 0 < θ := by linarith
  have := ph_down (p := p) (by positivity : 0 < z * θ ^ m) hθ.le
  unfold oo; rwa [show z * θ ^ (m + 1) = θ * (z * θ ^ m) by ring]

include hp in
theorem oo_up (m : ℕ) : θ⁻¹ ^ 6 * oo p θ z (m + 1) ≤ oo p θ z m := by
  have h0 : 0 < θ := by linarith
  have := ph_up hp.le (by positivity : 0 < z * θ ^ m) hθ.le
  unfold oo; rwa [show z * θ ^ (m + 1) = θ * (z * θ ^ m) by ring]

theorem oo_down_iter (k j : ℕ) : oo p θ z j ≤ (θ ^ p) ^ k * oo p θ z (j + k) := by
  have h0 : 0 < θ ^ p := Real.rpow_pos_of_pos (by linarith) _
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ ≤ _ := ih
      _ ≤ (θ ^ p) ^ k * (θ ^ p * oo p θ z (j + k + 1)) := by gcongr; exact oo_down hθ hz _
      _ = _ := by rw [pow_succ, add_assoc]; ring

include hp in
theorem oo_up_iter (k j : ℕ) : (θ⁻¹ ^ 6) ^ k * oo p θ z (j + k) ≤ oo p θ z j := by
  have h0 : 0 < θ := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ = (θ⁻¹ ^ 6) ^ k * (θ⁻¹ ^ 6 * oo p θ z (j + k + 1)) := by rw [pow_succ, add_assoc]; ring
      _ ≤ (θ⁻¹ ^ 6) ^ k * oo p θ z (j + k) := by gcongr; exact oo_up hp hθ hz _
      _ ≤ _ := ih

include hp hp1 hP in
theorem yy_le (m : ℕ) : yy p θ z P m * FF p θ z P ≤ 9 * oo p θ z (m + 1) := by
  have h0 : 0 < θ := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := params hp hp1 hθ
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hy0 : 0 ≤ yy p θ z P m := by
    rw [yy, y_eq]
    refine sum_nonneg fun k _ => mul_nonneg (d_nonneg (ff_zero hθ hz hP) (by positivity)
      (ff_succ hθ hz) k) ?_
    have h1 := oo_down (p := p) hθ hz (m - k)
    have h2 := oo_pos (p := p) hθ hz (m - k + 1)
    have h3 : θ⁻¹ ^ 3 * oo p θ z (m - k) ≤ θ⁻¹ ^ 3 * (θ ^ p * oo p θ z (m - k + 1)) := by gcongr
    nlinarith
  have hs : (θ⁻¹ ^ 3) < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
  have key : ∀ K : ℕ, yy p θ z P m * ((1 - (θ⁻¹ ^ 3) ^ (K + 1)) * FF p θ z P) ≤ 9 * oo p θ z (m + 1) := by
    intro K
    have h1 := y_le (f := ff p θ z P) (o := oo p θ z) (s := θ⁻¹ ^ 3) (t := θ ^ p) (q := θ⁻¹ ^ 6)
      (ff_zero hθ hz hP) (ff_nonneg hθ hz) (by positivity) (ff_succ hθ hz) (oo_pos hθ hz) a3 a1
      (by positivity) (by rw [← pow_add]; exact pow_le_one₀ hu0.le hu1.le) (oo_down hθ hz)
      (oo_up hp hθ hz) K m
    have h2 := le_ff_sum (p := p) (P := P) hθ hz (K + 1)
    have h3 : 1 - θ⁻¹ ^ 3 * θ⁻¹ ^ 6 ≤ 9 * (1 - θ⁻¹ ^ 3 * θ ^ p) := by
      have h4 := one_add_mul_le_pow (a := θ⁻¹ - 1) (by linarith) 9
      have h5 : θ⁻¹ ^ 2 ≤ θ⁻¹ := by nlinarith
      rw [add_sub_cancel] at h4
      push_cast at h4
      have h6 : θ⁻¹ ^ 3 * θ⁻¹ ^ 6 = θ⁻¹ ^ 9 := by ring
      rw [h6]; linarith
    have ho := oo_pos (p := p) hθ hz (m + 1)
    have h7 : 0 < 1 - θ⁻¹ ^ 3 * θ ^ p := by linarith
    have h8 : yy p θ z P m * ((1 - (θ⁻¹ ^ 3) ^ (K + 1)) * FF p θ z P) * (1 - θ⁻¹ ^ 3 * θ ^ p)
        ≤ 9 * oo p θ z (m + 1) * (1 - θ⁻¹ ^ 3 * θ ^ p) := by
      calc _ ≤ yy p θ z P m * (∑ k ∈ range (K + 1), ff p θ z P k) * (1 - θ⁻¹ ^ 3 * θ ^ p) := by gcongr
        _ = yy p θ z P m * ((1 - θ⁻¹ ^ 3 * θ ^ p) * ∑ k ∈ range (K + 1), ff p θ z P k) := by ring
        _ ≤ _ := h1
        _ ≤ 9 * (1 - θ⁻¹ ^ 3 * θ ^ p) * oo p θ z (m + 1) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h8 h7
  have hlim : Filter.Tendsto (fun K : ℕ => yy p θ z P m * ((1 - (θ⁻¹ ^ 3) ^ (K + 1)) * FF p θ z P))
      Filter.atTop (nhds (yy p θ z P m * ((1 - 0) * FF p θ z P))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs).comp
      (Filter.tendsto_add_atTop_nat 1)).const_sub 1 |>.mul_const _).const_mul _
  have := le_of_tendsto' hlim key
  rwa [sub_zero, one_mul] at this

include hp hp1 hP in
theorem le_yy {K m : ℕ} (hK2 : 2 ≤ θ ^ K) (hK4 : θ ^ K ≤ 4) (hK : K ≤ m) :
    oo p θ z (m + 1) ≤ 4 ^ 7 * (yy p θ z P m * FF p θ z P) := by
  have h0 : 0 < θ := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := params hp hp1 hθ
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hs : (θ⁻¹ ^ 3) < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
  have h1 := le_y (f := ff p θ z P) (o := oo p θ z) (s := θ⁻¹ ^ 3) (t := θ ^ p) (q := θ⁻¹ ^ 6)
    (ff_zero hθ hz hP) (ff_nonneg hθ hz) (by positivity) (ff_succ hθ hz) (oo_pos hθ hz) a3 a1
    (by positivity) (pow_le_one₀ hu0.le hu1.le) (oo_down hθ hz) (oo_up hp hθ hz) hK
    (ff_sum_le (p := p) (P := P) hθ hz (K + 1))
  have ho := oo_pos (p := p) hθ hz (m + 1)
  have e1 : (θ⁻¹ ^ 6) ^ K = ((θ ^ K)⁻¹) ^ 6 := by rw [← pow_mul, mul_comm, pow_mul, inv_pow]
  have h2 : (1 / 4 : ℝ) ^ 6 ≤ (θ⁻¹ ^ 6) ^ K := by
    rw [e1]; gcongr
    rw [one_div]; exact inv_anti₀ (by positivity) hK4
  have h3 : (θ⁻¹ ^ 3) ^ (K + 1) ≤ 1 / 2 := by
    have e : (θ⁻¹ ^ 3) ^ K = ((θ ^ K)⁻¹) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, inv_pow]
    have h4 : (θ ^ K)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hK2
    calc _ ≤ (θ⁻¹ ^ 3) ^ K := pow_le_pow_of_le_one (by positivity) hs.le (by omega)
      _ ≤ (1 / 2) ^ 3 := by rw [e]; gcongr
      _ ≤ 1 / 2 := by norm_num
  have h5 : (1 - θ⁻¹ ^ 3) ≤ 2 * (1 - θ⁻¹ ^ 3 * θ ^ p) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu1.le) hu0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hu1.le) hu0.le) hu0.le]
  have h6 : 0 < 1 - θ⁻¹ ^ 3 := by linarith
  have h7 : (1 - θ⁻¹ ^ 3) * oo p θ z (m + 1) ≤ (1 - θ⁻¹ ^ 3) * (4 ^ 7 * (yy p θ z P m * FF p θ z P)) := by
    have h8 : (1 - θ⁻¹ ^ 3) / 2 * (1 / 2) * (1 / 4) ^ 6 * oo p θ z (m + 1)
        ≤ (1 - θ⁻¹ ^ 3 * θ ^ p) * (1 - (θ⁻¹ ^ 3) ^ (K + 1)) * (θ⁻¹ ^ 6) ^ K * oo p θ z (m + 1) := by
      have g1 : 0 ≤ 1 - θ⁻¹ ^ 3 * θ ^ p := by linarith
      have g2 : (1 - θ⁻¹ ^ 3) / 2 * (1 / 2)
          ≤ (1 - θ⁻¹ ^ 3 * θ ^ p) * (1 - (θ⁻¹ ^ 3) ^ (K + 1)) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) g1
      refine mul_le_mul_of_nonneg_right (mul_le_mul g2 h2 (by positivity) ?_) ho.le
      exact mul_nonneg g1 (by linarith)
    have h9 := h8.trans h1
    change _ ≤ (1 - θ⁻¹ ^ 3) * FF p θ z P * yy p θ z P m at h9
    nlinarith
  exact le_of_mul_le_mul_left h7 h6

include hp hp1 hP in
theorem yy_nonneg {K : ℕ} (m : ℕ) (_ : K = K) : 0 ≤ yy p θ z P m := by
  have h0 : 0 < θ := by linarith
  obtain ⟨a1, -, -, -⟩ := params hp hp1 hθ
  rw [yy, y_eq]
  refine sum_nonneg fun k _ => mul_nonneg (d_nonneg (ff_zero hθ hz hP) (by positivity)
    (ff_succ hθ hz) k) ?_
  have h1 := oo_down (p := p) hθ hz (m - k)
  have h2 := oo_pos (p := p) hθ hz (m - k + 1)
  have h3 : θ⁻¹ ^ 3 * oo p θ z (m - k) ≤ θ⁻¹ ^ 3 * (θ ^ p * oo p θ z (m - k + 1)) := by gcongr
  nlinarith

include hp hp1 hP in
/-- Upper comparison of the jump kernel with the invariant weights. -/
theorem kap_le (i n : ℕ) : kap p θ z P i n * FF p θ z P ≤ 18 * rq (Xg θ z i) * oo p θ z (n + 1) := by
  have h0 : 0 < θ := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := params hp hp1 hθ
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hX := Xg_pos hθ hz i
  have hH := Hq_pos (Xg θ z i)
  have ho := oo_pos (p := p) hθ hz (n + 1)
  have hM := Mk_nonneg hu0.le hu1.le hX.le
  have h1 : kap p θ z P i n * FF p θ z P
      ≤ 9 * oo p θ z (n + 1) / Hq (Xg θ z i) * ∑ k ∈ range (n + 1), Mk θ⁻¹ (Xg θ z i) k * θ⁻¹⁻¹ ^ k := by
    rw [kap, sum_mul, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have h2 := yy_le (p := p) hp hp1 hθ hz hP (n - k)
    have h3 := oo_down_iter (p := p) hθ hz k (n - k + 1)
    rw [show n - k + 1 + k = n + 1 by omega] at h3
    have h4 : (θ ^ p) ^ k ≤ θ⁻¹⁻¹ ^ k := by rw [inv_inv]; gcongr
    have h5 : yy p θ z P (n - k) * FF p θ z P ≤ 9 * (θ⁻¹⁻¹ ^ k * oo p θ z (n + 1)) := by
      refine h2.trans ?_
      have := h3.trans (mul_le_mul_of_nonneg_right h4 ho.le)
      linarith
    calc _ = Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i) * (yy p θ z P (n - k) * FF p θ z P) := by ring
      _ ≤ Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i) * (9 * (θ⁻¹⁻¹ ^ k * oo p θ z (n + 1))) :=
        mul_le_mul_of_nonneg_left h5 (div_nonneg (hM k) hH.le)
      _ = _ := by ring
  have h2 := weighted_le hu0 hu1 (n + 1) (Mk θ⁻¹ (Xg θ z i)) hM (Mk_succ hu0.le hu1.le hX.le)
  have h3 := Mk_sum_le hu0.le hX.le (u := θ⁻¹) (n + 1)
  set T := ∑ k ∈ range (n + 1), Mk θ⁻¹ (Xg θ z i) k * θ⁻¹⁻¹ ^ k
  have h4 : T ≤ 2 * (Hq (Xg θ z i) * rq (Xg θ z i)) := by
    have h5 : 0 < 1 - θ⁻¹ ^ 2 := by nlinarith
    have h6 : 0 ≤ 1 - θ⁻¹ ^ 3 := by linarith [pow_le_one₀ hu0.le hu1.le (n := 3)]
    have h7 : 1 - θ⁻¹ ^ 3 ≤ 2 * (1 - θ⁻¹ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hu1.le) hu0.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hu1.le) hu0.le) hu0.le]
    have h8 : 0 ≤ Hq (Xg θ z i) * rq (Xg θ z i) := mul_nonneg hH.le (rq_nonneg hX.le)
    refine le_of_mul_le_mul_left ?_ h5
    calc _ ≤ _ := h2
      _ ≤ (1 - θ⁻¹ ^ 3) * (Hq (Xg θ z i) * rq (Xg θ z i)) := by gcongr
      _ ≤ 2 * (1 - θ⁻¹ ^ 2) * (Hq (Xg θ z i) * rq (Xg θ z i)) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := h1
    _ ≤ 9 * oo p θ z (n + 1) / Hq (Xg θ z i) * (2 * (Hq (Xg θ z i) * rq (Xg θ z i))) := by gcongr
    _ = _ := by field_simp; ring

include hp hp1 hP in
/-- Lower comparison of the jump kernel with the invariant weights. -/
theorem le_kap {K n : ℕ} (i : ℕ) (hK2 : 2 ≤ θ ^ K) (hK4 : θ ^ K ≤ 4) (hK : 2 * K ≤ n) :
    rq (Xg θ z i) * oo p θ z (n + 1) ≤ 4 ^ 14 * (kap p θ z P i n * FF p θ z P) := by
  have h0 : 0 < θ := by linarith
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hX := Xg_pos hθ hz i
  have hH := Hq_pos (Xg θ z i)
  have ho := oo_pos (p := p) hθ hz (n + 1)
  have hF := FF_pos (p := p) hθ hz hP
  have hM := Mk_nonneg hu0.le hu1.le hX.le
  have hr := rq_nonneg hX.le
  have e1 : (θ⁻¹ ^ 6) ^ K = ((θ ^ K)⁻¹) ^ 6 := by rw [← pow_mul, mul_comm, pow_mul, inv_pow]
  have h2 : (1 / 4 : ℝ) ^ 6 ≤ (θ⁻¹ ^ 6) ^ K := by
    rw [e1]; gcongr
    rw [one_div]; exact inv_anti₀ (by positivity) hK4
  have h3 : (θ⁻¹ ^ 3) ^ K ≤ 1 / 2 := by
    have e : (θ⁻¹ ^ 3) ^ K = ((θ ^ K)⁻¹) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, inv_pow]
    have h4 : (θ ^ K)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hK2
    calc _ ≤ ((1 : ℝ) / 2) ^ 3 := by rw [e]; gcongr
      _ ≤ 1 / 2 := by norm_num
  have h4 : (∑ k ∈ range K, Mk θ⁻¹ (Xg θ z i) k) / Hq (Xg θ z i) * ((1 / 4) ^ 13 * oo p θ z (n + 1))
      ≤ kap p θ z P i n * FF p θ z P := by
    rw [kap, sum_mul, Finset.sum_div, sum_mul]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by omega : K ≤ n + 1)) fun k _ _ => ?_)
    · have hk' : k < K := by simpa using hk
      have h5 := le_yy (p := p) hp hp1 hθ hz hP hK2 hK4 (by omega : K ≤ n - k)
      have h6 := oo_up_iter (p := p) hp hθ hz k (n - k + 1)
      rw [show n - k + 1 + k = n + 1 by omega] at h6
      have h7 : (1 / 4 : ℝ) ^ 6 * oo p θ z (n + 1) ≤ oo p θ z (n - k + 1) := by
        refine le_trans (mul_le_mul_of_nonneg_right (h2.trans ?_) ho.le) h6
        exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hu0.le hu1.le) hk'.le
      have h8 : (1 / 4 : ℝ) ^ 13 * oo p θ z (n + 1) ≤ yy p θ z P (n - k) * FF p θ z P := by nlinarith
      calc _ ≤ Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i) * (yy p θ z P (n - k) * FF p θ z P) :=
            mul_le_mul_of_nonneg_left h8 (div_nonneg (hM k) hH.le)
        _ = _ := by ring
    · exact mul_nonneg (mul_nonneg (div_nonneg (hM k) hH.le)
        (yy_nonneg (K := K) hp hp1 hθ hz hP _ rfl)) hF.le
  have h5 := le_Mk_sum hu0.le hu1.le hX.le (u := θ⁻¹) K
  have h6 : rq (Xg θ z i) / 2 ≤ (∑ k ∈ range K, Mk θ⁻¹ (Xg θ z i) k) / Hq (Xg θ z i) := by
    rw [le_div_iff₀ hH]
    refine le_trans ?_ h5
    have := mul_nonneg hH.le hr
    nlinarith
  have h7 := (mul_le_mul_of_nonneg_right h6 (by positivity :
    0 ≤ (1 / 4 : ℝ) ^ 13 * oo p θ z (n + 1))).trans h4
  have h8 : 0 ≤ rq (Xg θ z i) * oo p θ z (n + 1) := mul_nonneg hr ho.le
  nlinarith

end Law
end Lower
