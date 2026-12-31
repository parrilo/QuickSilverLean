import LeanCertificates.Lower.Operators
import LeanCertificates.Lower.Law

/-! # The values dominate the linear action -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

theorem bd_large {θ z η δ Λ V ε D μ h₀ : ℝ} {n m W L : ℕ}
    (hθ : 1 < θ) (hθ2 : θ ≤ 2) (hz : 0 < z) (hzW : z * θ ^ (W + 1) = 1) (hnW : 2 * n < W)
    (hD : ∑ m ∈ range (2 * W + 1), yy p₀ θ z (2 * W + 1) m ≤ D)
    (hη : 0 < η) (hδ : 0 < δ) (hΛ : η * L = Λ) (hV : 1 ≤ V) (hVΛ : 2 * V ≤ Λ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (e1 : 3 * V * (θ - 1) ≤ ε / 4) (e2 : η * (18 * Λ ^ 3) ≤ ε / 8)
    (e3 : η * (18 * V ^ 2 * Λ ^ 3) + V ^ 3 * δ ≤ ε / 8 * μ)
    (hμ : ∀ i < 2 * W + 1, ∀ k < 2 * W + 1, μ ≤ Mk θ⁻¹ (Xg θ z i) k)
    (hnV : θ ^ (n + 1) ≤ V) (hmn : m ≤ n) (hh1 : (θ ^ m)⁻¹ ≤ h₀) (hh2 : h₀ ≤ θ * (θ ^ m)⁻¹)
    (hh3 : h₀ ≤ 1) {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t) {a : ℕ → ℝ} (ha0 : ∀ j ∈ range (2 * n + 1), 0 < a j)
    (k : ℕ) (hk : Bd (Yl p₀ θ z (2 * W + 1)) η L δ θ n k h a) :
    Bd (Yl p₀ θ z (2 * W + 1)) η L δ θ n (k + 1) (h₀ :: h) (TL θ z D ε W n m a) := by
  have hθ0 : 0 < θ := by linarith
  set h' := (θ ^ m)⁻¹ with hh'
  have hh'0 : 0 < h' := by positivity
  set P := 2 * W + 1 with hP
  have hP0 : 0 < P := by omega
  set a₀ := W - n - m with ha₀
  set b₀ := a₀ + (2 * n + 1) with hb₀
  have hX : ∀ j, Xg θ z (a₀ + j) = vr θ n j * h' := by
    intro j
    have h1 : Xg θ z (a₀ + j) * (θ ^ n * θ ^ m) = θ ^ j := by
      unfold Xg
      calc _ = z * (θ ^ (a₀ + n + m + 1)) * θ ^ j := by ring
        _ = θ ^ j := by rw [show a₀ + n + m + 1 = W + 1 by omega, hzW, one_mul]
    unfold vr
    rw [hh', ← h1]; field_simp
  have hX' : ∀ j, Xg θ z (a₀ + j) / h' = vr θ n j := fun j => by rw [hX]; field_simp
  have hmem : ∀ i, i ∈ Ico a₀ b₀ ↔ ∃ j ∈ range (2 * n + 1), i = a₀ + j := by
    intro i
    simp only [mem_Ico, mem_range]
    constructor
    · intro h; exact ⟨i - a₀, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  let A : ℕ → ℝ := fun i => a (i - a₀)
  have hA0 : ∀ i ∈ Ico a₀ b₀, 0 < A i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := (hmem i).1 hi
    simpa [A] using ha0 j hj
  intro j hj v s hv1 hv2 hs hsum
  have H := cross (p := p₀) (k := k) (A := A) (V := V) (μ := μ) (h' := h') (by norm_num) (by norm_num) hθ hz hP0 hη hδ hΛ hV hVΛ hθ2 hε hε1 e1 e2 e3
      (fun i hi k hk => hμ i (by have := (mem_Ico.1 hi).2; omega) k (by omega)) hh'0 hh1 hh2 hh3 ?_
      (by omega : b₀ ≤ P) hD h0 (fun i hi => (hA0 i hi).le) ?_ (a₀ + j) ((hmem _).2 ⟨j, hj, rfl⟩) v s
      (by rw [hX']; exact hv1) (by rw [mul_div_assoc, hX']; exact hv2) hs hsum
  · refine le_trans (le_of_eq ?_) H
    unfold TL
    rw [← ha₀, sum_Ico_eq_sum_range, show b₀ - a₀ = 2 * n + 1 by omega]
    simp only [A, Nat.add_sub_cancel_left]; rfl
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := (hmem i).1 hi
    rw [mul_div_assoc, hX']
    refine le_trans ?_ hnV
    have h1 : vr θ n j ≤ θ ^ n := by
      unfold vr
      rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hθ.le (by have := mem_range.1 hj; omega)
    rw [pow_succ, mul_comm]; gcongr
  · intro i hi v s hv1 hv2 hs hsum
    obtain ⟨j, hj, rfl⟩ := (hmem i).1 hi
    rw [hX'] at hv1
    rw [mul_div_assoc, hX'] at hv2
    have := hk j hj v s hv1 hv2 hs hsum
    simpa [A] using this

theorem bd_small {Y : List (ℝ × ℝ)} (hY : Law Y) {θ η δ h₀ : ℝ} {n L : ℕ} (hθ : 1 < θ)
    (hη : 0 < η) (hL : 0 < L) (hδ : 0 < δ) (hh : 0 ≤ h₀) {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t)
    {a : ℕ → ℝ} (ha0 : ∀ j ∈ range (2 * n + 1), 0 < a j) (k : ℕ) (hk : Bd Y η L δ θ n (k + 1) h a) :
    Bd Y η L δ θ n (k + 1) (h₀ :: h) fun j => Real.exp (-(θ * vr θ n j * h₀)) * a j := by
  have hθ0 : 0 < θ := by linarith
  intro j hj v s hv1 hv2 hs hsum
  have hv : 0 < v := lt_of_lt_of_le (vr_pos hθ0 n j) hv1
  rw [List.sum_cons] at hsum
  refine le_trans ?_ (Gv_step hY hη hL hδ k hv h0 hh)
  have h1 := hk j hj v (s + h₀) hv1 hv2 (by linarith) (by linarith)
  have h2 : Real.exp (-(θ * vr θ n j * h₀)) ≤ Real.exp (-(v * h₀)) :=
    Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hv2 hh; linarith)
  refine le_add_of_le_of_nonneg (mul_le_mul h2 h1 (ha0 j hj).le (Real.exp_pos _).le) ?_
  refine sum_nonneg fun l _ => ?_
  split_ifs
  · refine mul_nonneg (by positivity) (mul_nonneg (div_nonneg (sq_nonneg _) (Zg_pos hη hL).le) ?_)
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (hY.pos y hy).1.le (Gv_nonneg hY hη hL hδ.le k h0)
  · exact le_rfl

/-- Induction over the schedule. -/
theorem bd_act {Y : List (ℝ × ℝ)} {θ z D ε ρ η δ : ℝ} {W n L : ℕ} {mm : ℝ → ℕ} {a : ℕ → ℝ}
    (hθ : 1 < θ) (hz : 0 < z) (hD : 1 ≤ D) (ha : ∀ j ∈ range (2 * n + 1), 0 < a j)
    (hbase : ∀ k, Bd Y η L δ θ n (k + 1) [] a)
    (large : ∀ t, ρ ≤ t → t ≤ 1 → ∀ h : List ℝ, (∀ x ∈ h, 0 ≤ x) → ∀ a : ℕ → ℝ,
      (∀ j ∈ range (2 * n + 1), 0 < a j) → ∀ k, Bd Y η L δ θ n k h a →
        Bd Y η L δ θ n (k + 1) (t :: h) (TL θ z D ε W n (mm t) a))
    (small : ∀ t, 0 ≤ t → ∀ h : List ℝ, (∀ x ∈ h, 0 ≤ x) → ∀ a : ℕ → ℝ,
      (∀ j ∈ range (2 * n + 1), 0 < a j) → ∀ k, Bd Y η L δ θ n (k + 1) h a →
        Bd Y η L δ θ n (k + 1) (t :: h) fun j => Real.exp (-(θ * vr θ n j * t)) * a j) (h : List ℝ) :
    (∀ t ∈ h, 0 ≤ t) → (∀ t ∈ h, t ≤ 1) → ∀ k, nbig ρ h ≤ k →
      Bd Y η L δ θ n (k + 1) h (act (TT θ z D ε ρ W n mm) h a) := by
  induction h with
  | nil => intro _ _ k _; exact hbase k
  | cons t h ih =>
    intro h0 h1 k hk
    have h0' : ∀ x ∈ h, 0 ≤ x := fun x hx => h0 x (by simp [hx])
    have h1' : ∀ x ∈ h, x ≤ 1 := fun x hx => h1 x (by simp [hx])
    have ec : nbig ρ (t :: h) = (if ρ ≤ t then 1 else 0) + nbig ρ h := by simp [nbig]
    have hp := act_pos (θ := θ) (z := z) (D := D) (ε := ε) (ρ := ρ) (W := W) (mm := mm) hθ hz hD h ha
    change Bd Y η L δ θ n (k + 1) (t :: h) (TT θ z D ε ρ W n mm t (act (TT θ z D ε ρ W n mm) h a))
    unfold TT
    by_cases ht : ρ ≤ t
    · rw [ec, ite_eq_left ht] at hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [ite_eq_left ht]
      exact large t ht (h1 t (by simp)) h h0' _ hp _ (ih h0' h1' k (by omega))
    · rw [ec, ite_eq_right ht, zero_add] at hk
      rw [ite_eq_right ht]
      exact small t (h0 t (by simp)) h h0' _ hp _ (ih h0' h1' k hk)

end Lower.Fix
