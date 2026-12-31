import LeanCertificates.Lower.Kaluza
import LeanCertificates.Lower.Restart

/-! # The overshoot masses as mixtures of geometric laws -/

open Finset

namespace Lower

noncomputable def cc (x : ℝ) (j : ℕ) : ℝ := Real.exp (-x) * (x ^ (j + 3) / (2 * (j.factorial * (j + 3))))

theorem cc_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ cc x j := by unfold cc; positivity
theorem cc_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < cc x j := by unfold cc; positivity

theorem cc_hasSum (x y : ℝ) : HasSum (fun j => cc x j * y ^ (j + 3)) (Ph x (x * y) - Ph x 0) := by
  set Y := x * y with hY
  have h0 : HasSum (fun n : ℕ => Y ^ n / n.factorial) (Real.exp Y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp Y
  have h1 := (hasSum_nat_add_iff' 1).2 h0
  have h2 := (hasSum_nat_add_iff' 2).2 h0
  have h3 := (hasSum_nat_add_iff' 3).2 h0
  have h := (((h1.mul_left (Y ^ 2 / 2)).sub (h2.mul_left Y)).add h3).mul_left (Real.exp (-x))
  convert h using 1
  · ext j
    have f1 : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f2 : ((j + 2).factorial : ℝ) = (j + 2) * ((j + 1) * j.factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul, f1]; push_cast; ring
    have f3 : ((j + 3).factorial : ℝ) = (j + 3) * ((j + 2) * ((j + 1) * j.factorial)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, f2]; push_cast; ring
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    rw [f1, f2, f3, cc, hY]
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    have : ((j:ℝ) + 2) ≠ 0 := by positivity
    have : ((j:ℝ) + 3) ≠ 0 := by positivity
    rw [mul_pow x y (j + 1), mul_pow x y (j + 2), mul_pow x y (j + 3)]
    field_simp
    ring
  · simp only [Ph, sum_range_succ, sum_range_zero, Nat.factorial]
    rw [show Y - x = Y + -x by ring, show (0:ℝ) - x = -x by ring, Real.exp_add]
    push_cast; ring

theorem cc_sum (x : ℝ) : HasSum (cc x) (Hq x * rq x) := by
  have := cc_hasSum x 1
  simpa [Hq_mul_rq] using this

theorem Mk_hasSum (u x : ℝ) (k : ℕ) :
    HasSum (fun j => cc x j * ((1 - u ^ (j + 3)) * (u ^ (j + 3)) ^ k)) (Mk u x k) := by
  have h := (cc_hasSum x (u ^ k)).sub (cc_hasSum x (u ^ (k + 1)))
  have e : Mk u x k = Ph x (x * u ^ k) - Ph x 0 - (Ph x (x * u ^ (k + 1)) - Ph x 0) := by
    unfold Mk; ring
  rw [e]
  convert h using 1
  ext j
  rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm k, mul_comm (k + 1), mul_add, mul_one, pow_add]
  ring

/-- Mixtures of geometric laws are log-convex; this form is additive. -/
theorem Mk_quad {u x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (k : ℕ) (l : ℝ) :
    0 ≤ Mk u x k - 2 * l * Mk u x (k + 1) + l ^ 2 * Mk u x (k + 2) := by
  have h := ((Mk_hasSum u x k).sub ((Mk_hasSum u x (k + 1)).mul_left (2 * l))).add
    ((Mk_hasSum u x (k + 2)).mul_left (l ^ 2))
  refine h.nonneg fun j => ?_
  have h1 : 0 ≤ 1 - u ^ (j + 3) := sub_nonneg.2 (pow_le_one₀ hu hu1)
  have h2 := cc_nonneg hx j
  have : 0 ≤ cc x j * ((1 - u ^ (j + 3)) * (u ^ (j + 3)) ^ k) * (1 - l * u ^ (j + 3)) ^ 2 := by positivity
  refine this.trans (le_of_eq ?_)
  ring

theorem logconvex_of_quad {B : ℕ → ℝ} (hB : ∀ k, 0 < B k)
    (h : ∀ k l, 0 ≤ B k - 2 * l * B (k + 1) + l ^ 2 * B (k + 2)) (k : ℕ) :
    B (k + 1) ^ 2 ≤ B k * B (k + 2) := by
  have h2 := hB (k + 2)
  have := mul_nonneg (h k (B (k + 1) / B (k + 2))) h2.le
  have e : (B k - 2 * (B (k + 1) / B (k + 2)) * B (k + 1) + (B (k + 1) / B (k + 2)) ^ 2 * B (k + 2))
      * B (k + 2) = B k * B (k + 2) - B (k + 1) ^ 2 := by field_simp; ring
  linarith

/-- The kernel as a mixture of delays. -/
theorem kap_hasSum (p θ z : ℝ) (P i n : ℕ) :
    HasSum (fun j => cc (Xg θ z i) j / Hq (Xg θ z i) * Ed (θ⁻¹ ^ (j + 3)) (yy p θ z P) n)
      (kap p θ z P i n) := by
  unfold kap Ed
  have h := hasSum_sum (s := range (n + 1)) fun k _ =>
    ((Mk_hasSum θ⁻¹ (Xg θ z i) k).div_const (Hq (Xg θ z i))).mul_right (yy p θ z P (n - k))
  convert h using 1
  ext j
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

section
variable {p θ z : ℝ} {P : ℕ} (hp : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) (hz : 0 < z) (hP : 0 < P)
include hθ hz hP

theorem ff_pos (k : ℕ) : 0 < ff p θ z P k := by
  refine sum_pos (fun i _ => ?_) ⟨0, by simpa using hP⟩
  have h1 := Xg_pos hθ hz i
  have h0 : 0 < θ⁻¹ := by positivity
  have h2 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  refine mul_pos (div_pos (Real.rpow_pos_of_pos h1 _) (Hq_pos _)) ?_
  refine (Mk_hasSum θ⁻¹ _ k).tsum_eq ▸ (Mk_hasSum θ⁻¹ _ k).summable.tsum_pos (fun j => ?_) 0 ?_
  · have : 0 ≤ 1 - θ⁻¹ ^ (j + 3) := sub_nonneg.2 (pow_le_one₀ h0.le h2.le)
    have := cc_nonneg h1.le j; positivity
  · have : 0 < 1 - θ⁻¹ ^ (0 + 3) := sub_pos.2 (pow_lt_one₀ h0.le h2 (by norm_num))
    have := cc_pos h1 0; positivity

theorem ff_logconvex (k : ℕ) : ff p θ z P (k + 1) ^ 2 ≤ ff p θ z P k * ff p θ z P (k + 2) := by
  refine logconvex_of_quad (ff_pos hθ hz hP) (fun k l => ?_) k
  unfold ff
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  have h1 := Xg_pos hθ hz i
  have h2 : 0 ≤ Xg θ z i ^ (-p) / Hq (Xg θ z i) := div_nonneg (Real.rpow_nonneg h1.le _) (Hq_pos _).le
  have := mul_nonneg h2 (Mk_quad (by positivity) (inv_le_one_of_one_le₀ hθ.le) h1.le k l)
  linarith

/-- The generating function of the renewal sequence, mode by mode. -/
theorem Bt_le {t : ℝ} (ht : 0 < t) (ht1 : θ⁻¹ ^ 3 * t < 1) {J : ℕ} {γ : ℕ → ℝ} {γ' : ℝ}
    (h1 : ∀ j < J, 1 - θ⁻¹ ^ (j + 3) ≤ γ j * (1 - θ⁻¹ ^ (j + 3) * t))
    (h2 : ∀ j, J ≤ j → 1 - θ⁻¹ ^ (j + 3) ≤ γ' * (1 - θ⁻¹ ^ (j + 3) * t)) :
    (Summable fun k => ff p θ z P k * t ^ k) ∧ Bt (ff p θ z P) t ≤ ∑ i ∈ range P,
      Xg θ z i ^ (-p) * (γ' * rq (Xg θ z i)
        + ∑ j ∈ range J, (γ j - γ') * (cc (Xg θ z i) j / Hq (Xg θ z i))) := by
  have hu : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hS : Summable fun k => ff p θ z P k * t ^ k := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ff_pos hθ hz hP k).le (by positivity))
      (fun k => ?_) ((summable_geometric_of_lt_one (by positivity) ht1).mul_left (ff p θ z P 0))
    have : ff p θ z P k ≤ (θ⁻¹ ^ 3) ^ k * ff p θ z P 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc _ ≤ _ := ff_succ hθ hz k
          _ ≤ θ⁻¹ ^ 3 * ((θ⁻¹ ^ 3) ^ k * ff p θ z P 0) := by gcongr
          _ = _ := by ring
    calc _ ≤ (θ⁻¹ ^ 3) ^ k * ff p θ z P 0 * t ^ k := by gcongr
      _ = _ := by rw [mul_pow]; ring
  refine ⟨hS, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun k => mul_nonneg (ff_pos hθ hz hP k).le (by positivity)) fun N => ?_
  have e : ∑ k ∈ range N, ff p θ z P k * t ^ k = ∑ i ∈ range P, Xg θ z i ^ (-p) / Hq (Xg θ z i)
      * ∑ k ∈ range N, Mk θ⁻¹ (Xg θ z i) k * t ^ k := by
    simp only [ff, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [e]
  refine sum_le_sum fun i _ => ?_
  have hx := Xg_pos hθ hz i
  set x := Xg θ z i
  have hH := Hq_pos x
  have s1 := hasSum_sum (s := range N) fun k _ => (Mk_hasSum θ⁻¹ x k).mul_right (t ^ k)
  have s2 : HasSum (fun j => γ' * cc x j + if j < J then (γ j - γ') * cc x j else 0)
      (γ' * (Hq x * rq x) + ∑ j ∈ range J, (γ j - γ') * cc x j) := by
    refine ((cc_sum x).mul_left γ').add ?_
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range J)
      (f := fun j => if j < J then (γ j - γ') * cc x j else 0) (fun j hj => by simp_all)
    rwa [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)] at this
  have key := hasSum_le (fun j => ?_) s1 s2
  · calc _ ≤ x ^ (-p) / Hq x * (γ' * (Hq x * rq x) + ∑ j ∈ range J, (γ j - γ') * cc x j) := by gcongr
      _ = _ := by
        have : ∑ j ∈ range J, (γ j - γ') * (cc x j / Hq x)
            = (∑ j ∈ range J, (γ j - γ') * cc x j) / Hq x := by
          rw [Finset.sum_div]; exact sum_congr rfl fun j _ => by ring
        rw [this]; field_simp
  · have ha : 0 ≤ θ⁻¹ ^ (j + 3) := by positivity
    have ha1 : θ⁻¹ ^ (j + 3) ≤ θ⁻¹ ^ 3 := pow_le_pow_of_le_one hu.le hu1.le (by omega)
    have hat : θ⁻¹ ^ (j + 3) * t < 1 := lt_of_le_of_lt (by gcongr) ht1
    have hc := cc_nonneg hx.le j
    have g1 : ∑ k ∈ range N, cc x j * ((1 - θ⁻¹ ^ (j + 3)) * (θ⁻¹ ^ (j + 3)) ^ k) * t ^ k
        = cc x j * ((1 - θ⁻¹ ^ (j + 3)) * ∑ k ∈ range N, (θ⁻¹ ^ (j + 3) * t) ^ k) := by
      simp only [mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
    have g2 : (∑ k ∈ range N, (θ⁻¹ ^ (j + 3) * t) ^ k) * (1 - θ⁻¹ ^ (j + 3) * t) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [show 0 ≤ (θ⁻¹ ^ (j + 3) * t) ^ N by positivity]
    have g3 : 0 ≤ ∑ k ∈ range N, (θ⁻¹ ^ (j + 3) * t) ^ k := sum_nonneg fun k _ => by positivity
    have fin : ∀ g : ℝ, 1 - θ⁻¹ ^ (j + 3) ≤ g * (1 - θ⁻¹ ^ (j + 3) * t) →
        cc x j * ((1 - θ⁻¹ ^ (j + 3)) * ∑ k ∈ range N, (θ⁻¹ ^ (j + 3) * t) ^ k) ≤ g * cc x j := by
      intro g hg
      have hd : 0 < 1 - θ⁻¹ ^ (j + 3) * t := by linarith
      have hg0 : 0 ≤ g := by
        by_contra h
        have := mul_neg_of_neg_of_pos (not_le.1 h) hd
        have : θ⁻¹ ^ (j + 3) ≤ 1 := pow_le_one₀ hu.le hu1.le
        linarith
      have := mul_le_mul_of_nonneg_right hg g3
      have := mul_le_mul_of_nonneg_left g2 hg0
      calc _ ≤ cc x j * g := mul_le_mul_of_nonneg_left (by linarith) hc
        _ = _ := mul_comm _ _
    rw [g1]
    split_ifs with h
    · refine (fin _ (h1 j h)).trans (le_of_eq (by ring))
    · refine (fin _ (h2 j (not_lt.1 h))).trans (le_of_eq (by ring))

end
end Lower
