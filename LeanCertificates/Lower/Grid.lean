import Mathlib

/-! # Sums over a fine grid against a step function -/

open Finset

namespace Lower

/-- First index `k` with `u ≤ s + k l`. -/
noncomputable def kx (s l u : ℝ) : ℕ := ⌈(u - s) / l⌉₊

theorem kx_le {s l u : ℝ} (hl : 0 < l) (k : ℕ) : kx s l u ≤ k ↔ u ≤ s + k * l := by
  rw [kx, Nat.ceil_le, div_le_iff₀ hl]; constructor <;> intro h <;> linarith

theorem lt_kx {s l u : ℝ} (hl : 0 < l) (k : ℕ) : k < kx s l u ↔ s + k * l < u := by
  rw [← not_le, kx_le hl, not_le]

theorem kx_mono {s l u v : ℝ} (hl : 0 < l) (h : u ≤ v) : kx s l u ≤ kx s l v :=
  Nat.ceil_le_ceil (by gcongr)

theorem kx_near {s l u v : ℝ} (hl : 0 < l) (hs : s ≤ u) (h : u ≤ v) :
    |l * ((kx s l v : ℝ) - kx s l u) - (v - u)| ≤ l := by
  have b : ∀ w, s ≤ w → w - s ≤ l * kx s l w ∧ l * kx s l w < w - s + l := by
    intro w hw
    have h0 : 0 ≤ (w - s) / l := div_nonneg (by linarith) hl.le
    have h1 := Nat.le_ceil ((w - s) / l)
    have h2 := Nat.ceil_lt_add_one h0
    rw [div_le_iff₀ hl] at h1
    have h3 : ((⌈(w - s) / l⌉₊ : ℝ)) * l < ((w - s) / l + 1) * l := by gcongr
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at h3
    unfold kx
    constructor <;> linarith
  have h1 := b u hs
  have h2 := b v (hs.trans h)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem bins {l s : ℝ} (hl : 0 < l) {t h g : ℕ → ℝ} (ht : Monotone t) (hs : s ≤ t 0) (M : ℕ)
    (hg : ∀ a < M, ∀ k : ℕ, t a ≤ s + k * l → s + k * l < t (a + 1) → h a ≤ g k) :
    ∑ a ∈ range M, h a * (t (a + 1) - t a) - l * ∑ a ∈ range M, |h a|
      ≤ l * ∑ k ∈ Ico (kx s l (t 0)) (kx s l (t M)), g k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h0 := ih fun a ha => hg a (by omega)
    rw [sum_range_succ, sum_range_succ,
      ← sum_Ico_consecutive _ (kx_mono hl (ht (Nat.zero_le M))) (kx_mono hl (ht (Nat.le_succ M)))]
    have h1 : ((kx s l (t (M + 1)) : ℝ) - kx s l (t M)) * h M
        ≤ ∑ k ∈ Ico (kx s l (t M)) (kx s l (t (M + 1))), g k := by
      have : ∑ _k ∈ Ico (kx s l (t M)) (kx s l (t (M + 1))), h M
          ≤ ∑ k ∈ Ico (kx s l (t M)) (kx s l (t (M + 1))), g k :=
        sum_le_sum fun k hk => hg M (by omega) k ((kx_le hl k).1 (mem_Ico.1 hk).1)
          ((lt_kx hl k).1 (mem_Ico.1 hk).2)
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (kx_mono hl (ht (Nat.le_succ M)))] at this
      exact this
    have h2 := kx_near (s := s) hl (hs.trans (ht (Nat.zero_le M))) (ht (Nat.le_succ M))
    have h3 : h M * (t (M + 1) - t M) - l * |h M|
        ≤ l * (((kx s l (t (M + 1)) : ℝ) - kx s l (t M)) * h M) := by
      have e : h M * (t (M + 1) - t M) - l * (((kx s l (t (M + 1)) : ℝ) - kx s l (t M)) * h M)
          = -((l * ((kx s l (t (M + 1)) : ℝ) - kx s l (t M)) - (t (M + 1) - t M)) * h M) := by ring
      have := neg_abs_le ((l * ((kx s l (t (M + 1)) : ℝ) - kx s l (t M)) - (t (M + 1) - t M)) * h M)
      rw [abs_mul] at this
      have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (h M))
      linarith
    have := mul_le_mul_of_nonneg_left h1 hl.le
    rw [mul_add, mul_add]
    linarith

end Lower
