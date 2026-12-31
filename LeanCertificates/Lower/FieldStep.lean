import LeanCertificates.Lower.Field
import LeanCertificates.Lower.CoupleScaled

/-! # One large step with fields -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)
local notation "s₀" => (17 / 10 : ℝ)

attribute [local irreducible] dat

/-- The fields are supported in `[a, b)`. -/
def Supp (S : List (ℤ → Bool)) (a b : ℤ) : Prop := ∀ Z ∈ S, ∀ q, q < a ∨ b ≤ q → Z q = false

/-- What `table_line` provides for one grid. -/
structure Pol (C θ : ℝ) (N : ℕ) (po : ℤ → Bool → ℕ) : Prop where
  low : ∀ q : ℤ, q < -(3 * N) → ∀ b, po q b = if b then 1024 else 0
  high : ∀ q : ℤ, 4 * N ≤ q → ∀ b, po q b = 0
  main : ∀ (Z : ℤ → Bool) (Q : ℤ), (∀ q, Q ≤ q → Z q = false) → ∃ E : ℤ → ℝ,
      (∀ q, Pos dat (un N po Z q) (wn N Z q) (θ ^ q) (E q)) ∧
      (∀ q : ℤ, q < -(9 * N) → mean (un N po Z q) (br dat) - E q ≤ rq (θ ^ q)) ∧
      ∀ a b : ℕ, Q ≤ (4 + b) * N → 23754 / 1000000 - C * Real.log θ ≤
        Real.log θ * ∑ q ∈ Ico ((-9 - (a : ℤ)) * N) ((4 + b) * N),
          (θ ^ q) ^ (-p₀) * Gr dat (un N po Z q) (wn N Z q) (θ ^ q) (E q)

theorem table_pol : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : ℝ) (N : ℕ), 1 < θ → 0 < N → θ ^ N = 17 / 10 → ∃ po, Pol C θ N po := by
  obtain ⟨C, hC, H⟩ := table_line
  refine ⟨C, hC, fun θ N h1 h2 h3 => ?_⟩
  obtain ⟨po, a, b, c⟩ := H θ N h1 h2 h3
  exact ⟨po, a, b, c⟩

theorem nw_low {C θ : ℝ} {N : ℕ} {po : ℤ → Bool → ℕ} (h : Pol C θ N po) {Z : ℤ → Bool} {U : ℕ} (hU : U < 1024) {q : ℤ}
    (hq : q < -(3 * N)) : nw po Z U q = Z q := by
  unfold nw; rw [h.low q hq]; cases Z q <;> simp [hU]

theorem nw_high {C θ : ℝ} {N : ℕ} {po : ℤ → Bool → ℕ} (h : Pol C θ N po) {Z : ℤ → Bool} {U : ℕ} {q : ℤ}
    (hq : 4 * N ≤ q) : nw po Z U q = false := by
  unfold nw; rw [h.high q hq]; simp

theorem supp_upd {C θ : ℝ} {N : ℕ} {po : ℤ → Bool → ℕ} (h : Pol C θ N po) {S : List (ℤ → Bool)} {a b : ℤ}
    (hS : Supp S a b) (ha : a ≤ -(3 * N)) (hb : 4 * N ≤ b) : Supp (upd po S) a b := by
  intro Z hZ q hq
  obtain ⟨Z₀, hZ₀, hZ⟩ := List.mem_flatMap.1 hZ
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hZ
  rcases hq with hq | hq
  · rw [nw_low h (List.mem_range.1 hU) (by omega)]; exact hS Z₀ hZ₀ q (Or.inl hq)
  · exact nw_high h (by omega)

theorem glob : Glob2 dat := (statB_sound stat).1

theorem br_zero : br dat 0 = 0 := by
  have := (mean_zero glob (us := []) fun U _ => rfl).2.2
  rwa [mean_const (k := 0) fun U _ => rfl] at this

/-- The table, for one old field, on a window that contains the support. -/
theorem table_window {C θ : ℝ} {N : ℕ} {po : ℤ → Bool → ℕ} (h : Pol C θ N po) (hθ : 1 < θ) (hN : 0 < N)
    {Z : ℤ → Bool} {a b Q : ℤ} (h1 : ∀ q, q < a + 9 * N → Z q = false) (h2 : ∀ q, Q ≤ q → Z q = false)
    (ha : a ≤ -(12 * N)) (hQ : 4 * N ≤ Q) (hb : Q + N ≤ b) : ∃ E : ℤ → ℝ,
      (∀ q, Pos dat (un N po Z q) (wn N Z q) (θ ^ q) (E q)) ∧
      (∀ q : ℤ, q < -(9 * N) → mean (un N po Z q) (br dat) - E q ≤ rq (θ ^ q)) ∧
      23754 / 1000000 - C * Real.log θ ≤ Real.log θ * ∑ q ∈ Ico a b,
          (θ ^ q) ^ (-p₀) * Gr dat (un N po Z q) (wn N Z q) (θ ^ q) (E q) := by
  have hθ0 : 0 < θ := by linarith
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨E, e1, e2, e3⟩ := h.main Z Q h2
  -- the inner range
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, a ≤ (-9 - (m : ℤ)) * N ∧ (-9 - (m : ℤ)) * N < a + N := by
    have k1 : -a / N * N ≤ -a := Int.ediv_mul_le _ hNz.ne'
    have k2 : -a < (-a / N + 1) * N := Int.lt_ediv_add_one_mul_self _ hNz
    have k3 : 12 ≤ -a / N := by rw [Int.le_ediv_iff_mul_le hNz]; linarith
    refine ⟨(-a / N - 9).toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (by omega)]; linarith
    · rw [Int.toNat_of_nonneg (by omega)]; linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (4 + (n : ℤ)) * N ≤ b ∧ Q ≤ (4 + (n : ℤ)) * N := by
    have k1 : b / N * N ≤ b := Int.ediv_mul_le _ hNz.ne'
    have k2 : b < (b / N + 1) * N := Int.lt_ediv_add_one_mul_self _ hNz
    have k3 : 4 ≤ b / N := by rw [Int.le_ediv_iff_mul_le hNz]; linarith
    refine ⟨(b / N - 4).toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (by omega)]; linarith
    · rw [Int.toNat_of_nonneg (by omega)]; linarith
  -- outside the inner range everything vanishes
  have hz : ∀ q, ¬ ((-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N) → wn N Z q = 0 ∧
      ∀ U < 1024, wdOf (un N po Z q) U = 0 := by
    intro q hq
    have h3 : ∀ t : ℕ, t < 7 → Z (q + N * t) = false ∧ ∀ U < 1024, nw po Z U (q + N * t) = false := by
      intro t ht
      have t0 : (0 : ℤ) ≤ N * t := by positivity
      have t1 : (N : ℤ) * t ≤ N * 6 := by gcongr; omega
      by_cases hq' : q < (-9 - (m : ℤ)) * N
      · have h4 : Z (q + N * t) = false := h1 _ (by linarith)
        exact ⟨h4, fun U hU => by rw [nw_low h hU (by linarith)]; exact h4⟩
      · have hq2 : (4 + (n : ℤ)) * N ≤ q := by
          by_contra h5; exact hq ⟨not_lt.1 hq', not_le.1 h5⟩
        exact ⟨h2 _ (by linarith), fun U hU => nw_high h (by linarith)⟩
    exact ⟨wn_zero fun t ht => (h3 t ht).1, fun U hU => by rw [wn_nw]; exact wn_zero fun t ht => (h3 t ht).2 U hU⟩
  have hz' : ∀ q, ¬ ((-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N) →
      Pos dat (un N po Z q) (wn N Z q) (θ ^ q) 0 ∧ mean (un N po Z q) (br dat) - 0 ≤ rq (θ ^ q) ∧
      Gr dat (un N po Z q) (wn N Z q) (θ ^ q) 0 = 0 := by
    intro q hq
    obtain ⟨z1, z2⟩ := hz q hq
    obtain ⟨m1, m2, m3⟩ := mean_zero glob z2
    have hX : 0 < θ ^ q := by positivity
    have r0 := rq_pos hX
    have r1 := rq_le_one (x := θ ^ q)
    have u0 := (ul_bounds hX.le).1
    refine ⟨?_, by rw [m3]; linarith, ?_⟩
    · unfold Pos; rw [z1, m3, br_zero]
      refine ⟨by linarith, by linarith, ?_⟩
      have : (0 : ℝ) < (dat.fr : ℝ) / 1000 := by rw [glob.fr]; norm_num
      have := mul_pos this r0; linarith
    · unfold Gr; rw [z1, m1, m2, m3, br_zero]
      have f0 : Fr dat 0 = 0 := by unfold Fr; rw [glob.f0]; simp
      rw [f0]; simp only [sub_zero, per_zero, mul_zero, add_zero]
  let E' : ℤ → ℝ := fun q => if (-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N then E q else 0
  have hE1 : ∀ q, (-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N → E' q = E q := fun q hq => ite_eq_left hq
  have hE2 : ∀ q, ¬ ((-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N) → E' q = 0 := fun q hq => ite_eq_right hq
  refine ⟨E', fun q => ?_, fun q hq => ?_, ?_⟩
  · by_cases hc : (-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N
    · rw [hE1 q hc]; exact e1 q
    · rw [hE2 q hc]; exact (hz' q hc).1
  · by_cases hc : (-9 - (m : ℤ)) * N ≤ q ∧ q < (4 + (n : ℤ)) * N
    · rw [hE1 q hc]; exact e2 q hq
    · rw [hE2 q hc]; exact (hz' q hc).2.1
  · refine (e3 m n hn2).trans (le_of_eq ?_)
    refine congrArg (Real.log θ * ·) ?_
    have hsub : Ico ((-9 - (m : ℤ)) * N) ((4 + n) * N) ⊆ Ico a b := Ico_subset_Ico hm1 hn1
    rw [← sum_subset hsub]
    · exact sum_congr rfl fun q hq => by rw [hE1 q (mem_Ico.1 hq)]
    · intro q _ hq
      rw [mem_Ico] at hq
      rw [hE2 q hq, (hz' q hq).2.2, mul_zero]

end Lower.Fix
