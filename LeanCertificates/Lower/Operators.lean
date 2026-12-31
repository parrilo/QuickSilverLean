import LeanCertificates.Lower.FieldLarge
import LeanCertificates.Lower.Prefix
import LeanCertificates.Lower.Constants

/-! # The exact linear action of a schedule on arrays -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

attribute [local irreducible] dat mean

/-! ### The gain constant -/

theorem Ig_ge : -0.0236995 < Ig p₀ := by
  have h := neg_I_lt
  have hπ := Real.pi_pos
  have e : pLB = p₀ := by norm_num [pLB]
  rw [e] at h
  set a := Real.pi * p₀ / 4 with ha
  have a0 : 0 < a := by positivity
  have a1 : a < Real.pi / 4 := by rw [ha]; linarith
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have hs4 : 0 < Real.sin (4 * a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e1 : 3 * Real.pi * p₀ / 4 = 3 * a := by rw [ha]; ring
  have e2 : p₀ * Real.sin (Real.pi * p₀) = p₀ * Real.sin (4 * a) := by rw [ha]; congr 2; ring
  have e3 : Real.pi * p₀ = 4 * a := by rw [ha]; ring
  have key : Real.sin (4 * a) - 2 * Real.cos a * Real.sin a = 2 * Real.cos (3 * a) * Real.sin a := by
    have h1 : Real.sin (4 * a) = Real.sin (3 * a) * Real.cos a + Real.cos (3 * a) * Real.sin a := by
      rw [← Real.sin_add]; congr 1; ring
    have h2 : 2 * Real.cos a * Real.sin a = Real.sin (3 * a) * Real.cos a - Real.cos (3 * a) * Real.sin a := by
      rw [← Real.sin_sub, show 3 * a - a = 2 * a by ring, Real.sin_two_mul]; ring
    rw [h1, h2]; ring
  have e4 : Ig p₀ = 2 * Real.pi * 2 ^ (-p₀ / 2) * Real.cos (3 * a) / (p₀ * Real.sin (4 * a)) := by
    unfold Ig
    rw [← ha, e3]
    have h1 : 1 / Real.sin a - 2 * Real.cos a / Real.sin (4 * a) = 2 * Real.cos (3 * a) / Real.sin (4 * a) := by
      rw [div_sub_div _ _ hs.ne' hs4.ne', div_eq_div_iff (by positivity) hs4.ne', one_mul]
      linear_combination Real.sin (4 * a) * key
    rw [h1]; field_simp
  rw [e1, e2, ← e4] at h
  linarith

/-! ### Small steps and the upper bound of the potential -/

theorem pot_small {θ t : ℝ} {N n : ℕ} (hθ : 1 < θ) (ht : 0 ≤ t) {S : List (ℤ → Bool)} (hS : S ≠ []) {a : ℕ → ℝ}
    (ha : ∀ j ∈ range (2 * n + 1), 0 < a j) :
    VV θ N n S a - 3 / 2 * (θ * (Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p₀))) * t
      ≤ VV θ N n S fun j => Real.exp (-(θ * vr θ n j * t)) * a j := by
  have hθ0 : 0 < θ := by linarith
  have hl := Real.log_pos hθ
  unfold VV
  have e : 3 / 2 * (θ * (Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p₀))) * t
      = Real.log θ * ∑ j ∈ range (2 * n + 1), 3 / 2 * (θ * t) * vr θ n j ^ (1 - p₀) := by rw [← mul_sum]; ring
  rw [e, ← mul_sub, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) hl.le
  have hv := vr_pos hθ0 n j
  have e1 : ((j : ℤ) - n + n).toNat = j := by omega
  unfold pt'
  beta_reduce
  rw [e1, Real.log_mul (Real.exp_pos _).ne' (ha j hj).ne', Real.log_exp, show (1 - p₀ : ℝ) = 1 + -p₀ by ring,
    Real.rpow_add hv, Real.rpow_one]
  have h1 := (rh_bd N hS ((j : ℤ) - n)).2
  have h2 : 0 ≤ vr θ n j ^ (-p₀) * (θ * vr θ n j * t) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  linarith

theorem Bh_le (N : ℕ) {S : List (ℤ → Bool)} (hS : S ≠ []) (q : ℤ) : Bh N S q ≤ ∑ j ∈ range 128, |Fr dat j| :=
  av_le hS fun Z _ => (le_abs_self _).trans
    (single_le_sum (f := fun j => |Fr dat j|) (fun _ _ => abs_nonneg _) (mem_range.2 (wn_lt N Z q)))

/-- Weights of the linear upper bound. -/
noncomputable def uu (θ : ℝ) (n j : ℕ) : ℝ := Real.log θ * (vr θ n j ^ (-p₀) * (2 / vr θ n j))

theorem uu_pos {θ : ℝ} (hθ : 1 < θ) (n j : ℕ) : 0 < uu θ n j := by
  have := vr_pos (by linarith : 0 < θ) n j; have := Real.log_pos hθ
  unfold uu; positivity

theorem pot_upper {θ : ℝ} (hθ : 1 < θ) (N n : ℕ) : ∃ K : ℝ, ∀ S : List (ℤ → Bool), S ≠ [] → ∀ a : ℕ → ℝ,
    (∀ j ∈ range (2 * n + 1), 0 < a j) → VV θ N n S a ≤ ∑ j ∈ range (2 * n + 1), uu θ n j * a j + K := by
  have hθ0 : 0 < θ := by linarith
  have hl := Real.log_pos hθ
  refine ⟨Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) * (3 / 2 * |Real.log (vr θ n j / 2)|
    + ∑ j ∈ range 128, |Fr dat j|), fun S hS a ha => ?_⟩
  have e : ∑ j ∈ range (2 * n + 1), uu θ n j * a j
      = Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) * (a j / (vr θ n j / 2)) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    have := (vr_pos hθ0 n j).ne'
    unfold uu; field_simp
  rw [e, ← mul_add, ← sum_add_distrib]
  unfold VV
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) hl.le
  have hv := vr_pos hθ0 n j
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hv.le _)
  have e1 : ((j : ℤ) - n + n).toNat = j := by omega
  unfold pt'
  beta_reduce
  rw [e1]
  obtain ⟨r1, r2⟩ := rh_bd N hS ((j : ℤ) - n)
  have hB := Bh_le N hS ((j : ℤ) - n)
  set ρ := rh N S ((j : ℤ) - n)
  have hρ : 0 < ρ := by linarith
  have haj := ha j hj
  have h1 := Real.log_le_sub_one_of_pos (show 0 < a j / (vr θ n j / 2 * ρ) by positivity)
  rw [Real.log_div haj.ne' (by positivity), Real.log_mul (by positivity) hρ.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
  have h3 : ρ * (a j / (vr θ n j / 2 * ρ) - 1) = a j / (vr θ n j / 2) - ρ := by field_simp
  rw [h3] at h2
  have h4 : ρ * Real.log (vr θ n j / 2) ≤ 3 / 2 * |Real.log (vr θ n j / 2)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hρ.le).trans (mul_le_mul_of_nonneg_right r2 (abs_nonneg _))
  linarith

/-! ### The operators -/

/-- One step: large steps cross, small steps only count survivors. -/
noncomputable def TT (θ z D ε ρ : ℝ) (W n : ℕ) (mm : ℝ → ℕ) (t : ℝ) (a : ℕ → ℝ) : ℕ → ℝ :=
  if ρ ≤ t then TL θ z D ε W n (mm t) a else fun j => Real.exp (-(θ * vr θ n j * t)) * a j

section
variable {θ z D ε ρ : ℝ} {W n : ℕ} {mm : ℝ → ℕ}

theorem kapD_nonneg (hθ : 1 < θ) (hz : 0 < z) (hD : 1 ≤ D) (i j : ℕ) : 0 ≤ kap p₀ θ z (2 * W + 1) i j / D := by
  have hθ0 : 0 < θ := by linarith
  exact div_nonneg (sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (Mk_pos (by positivity) (inv_lt_one_of_one_lt₀ hθ) (Xg_pos hθ hz i) k).le (Hq_pos _).le)
      (yy_pos (by norm_num) (by norm_num) hθ hz (by omega) _).le) (by linarith)

/-- Pull a positive functional back through one step. -/
theorem pull (hθ : 1 < θ) (hz : 0 < z) (hD : 1 ≤ D) (t : ℝ) {u : ℕ → ℝ} (hu : ∀ j ∈ range (2 * n + 1), 0 < u j) :
    ∃ u' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < u' j) ∧ ∀ x : ℕ → ℝ,
      ∑ j ∈ range (2 * n + 1), u j * TT θ z D ε ρ W n mm t x j = ∑ j ∈ range (2 * n + 1), u' j * x j := by
  unfold TT
  split_ifs
  · set i₀ := W - n - mm t with hi
    let h : ℕ → ℝ := fun j => Hq (Xg θ z (i₀ + j)) * Real.exp (-ε)
    have hh : ∀ j, 0 < h j := fun j => mul_pos (Hq_pos _) (Real.exp_pos _)
    refine ⟨fun j => u j * h j * (1 - rq (Xg θ z (i₀ + j)))
      + ∑ i ∈ range (2 * n + 1), u i * h i * (kap p₀ θ z (2 * W + 1) (i₀ + i) (i₀ + j) / D), fun j hj => ?_, fun x => ?_⟩
    · refine add_pos_of_pos_of_nonneg (mul_pos (mul_pos (hu j hj) (hh j)) ?_)
        (sum_nonneg fun i hi => mul_nonneg (mul_pos (hu i hi) (hh i)).le (kapD_nonneg hθ hz hD _ _))
      rw [one_sub_rq]; exact div_pos (Real.exp_pos _) (Hq_pos _)
    · have e1 : ∀ j, u j * TL θ z D ε W n (mm t) x j = u j * h j * (1 - rq (Xg θ z (i₀ + j))) * x j
          + ∑ i ∈ range (2 * n + 1), u j * h j * (kap p₀ θ z (2 * W + 1) (i₀ + j) (i₀ + i) / D) * x i := fun j => by
        unfold TL; rw [mul_add, mul_add, mul_sum, mul_sum]
        congr 1
        · simp only [h]; ring
        · exact sum_congr rfl fun i _ => by simp only [h]; ring
      simp only [e1, add_mul, sum_mul]
      rw [sum_add_distrib, sum_add_distrib, sum_comm]
  · refine ⟨fun j => u j * Real.exp (-(θ * vr θ n j * t)), fun j hj => mul_pos (hu j hj) (Real.exp_pos _), fun x => ?_⟩
    exact sum_congr rfl fun j _ => by ring

theorem pull_act (hθ : 1 < θ) (hz : 0 < z) (hD : 1 ≤ D) (l : List ℝ) : ∀ {u : ℕ → ℝ}, (∀ j ∈ range (2 * n + 1), 0 < u j) →
    ∃ u' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < u' j) ∧ ∀ x : ℕ → ℝ,
      ∑ j ∈ range (2 * n + 1), u j * act (TT θ z D ε ρ W n mm) l x j = ∑ j ∈ range (2 * n + 1), u' j * x j := by
  induction l with
  | nil => intro u hu; exact ⟨u, hu, fun x => rfl⟩
  | cons t l ih =>
    intro u hu
    obtain ⟨u₁, h1, h2⟩ := pull (ε := ε) (ρ := ρ) (W := W) (mm := mm) hθ hz hD t hu
    obtain ⟨u₂, h3, h4⟩ := ih h1
    exact ⟨u₂, h3, fun x => (h2 _).trans (h4 x)⟩

theorem TT_smul (t c : ℝ) (x : ℕ → ℝ) : TT θ z D ε ρ W n mm t (fun j => c * x j) = fun j => c * TT θ z D ε ρ W n mm t x j := by
  unfold TT
  split_ifs
  · funext j; unfold TL
    have : ∀ i, kap p₀ θ z (2 * W + 1) (W - n - mm t + j) (W - n - mm t + i) / D * (c * x i)
      = c * (kap p₀ θ z (2 * W + 1) (W - n - mm t + j) (W - n - mm t + i) / D * x i) := fun i => by ring
    simp only [this]; rw [← mul_sum]; ring
  · funext j; ring

theorem act_smul (l : List ℝ) (c : ℝ) (x : ℕ → ℝ) :
    act (TT θ z D ε ρ W n mm) l (fun j => c * x j) = fun j => c * act (TT θ z D ε ρ W n mm) l x j := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change TT θ z D ε ρ W n mm t (act (TT θ z D ε ρ W n mm) l fun j => c * x j) = _
    rw [ih, TT_smul]; rfl

theorem TT_pos (hθ : 1 < θ) (hz : 0 < z) (hD : 1 ≤ D) (t : ℝ) {x : ℕ → ℝ} (hx : ∀ j ∈ range (2 * n + 1), 0 < x j) :
    ∀ j ∈ range (2 * n + 1), 0 < TT θ z D ε ρ W n mm t x j := by
  intro j hj
  unfold TT
  split_ifs
  · refine mul_pos (mul_pos (Hq_pos _) (Real.exp_pos _)) (add_pos_of_pos_of_nonneg (mul_pos ?_ (hx j hj))
      (sum_nonneg fun i hi => mul_nonneg (kapD_nonneg hθ hz hD _ _) (hx i hi).le))
    rw [one_sub_rq]; exact div_pos (Real.exp_pos _) (Hq_pos _)
  · exact mul_pos (Real.exp_pos _) (hx j hj)

theorem act_pos (hθ : 1 < θ) (hz : 0 < z) (hD : 1 ≤ D) (l : List ℝ) {x : ℕ → ℝ} (hx : ∀ j ∈ range (2 * n + 1), 0 < x j) :
    ∀ j ∈ range (2 * n + 1), 0 < act (TT θ z D ε ρ W n mm) l x j := by
  induction l with
  | nil => exact hx
  | cons t l ih => exact TT_pos hθ hz hD t ih
end

end Lower.Fix
