import LeanCertificates.Lower.TabAll

/-! # The table on a geometric grid indexed by the integers

`θ^N = 1.7`. A field is a map `Z : ℤ → Bool`; the word at `q` reads `Z` at `q, q+N, …, q+6N`. -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)
local notation "s₀" => (17 / 10 : ℝ)

noncomputable def wn (N : ℕ) (Z : ℤ → Bool) (q : ℤ) : ℕ := ∑ t ∈ range 7, if Z (q + N * t) then 2 ^ t else 0

/-- Thresholds of the seven bits read at `q`. -/
def un (N : ℕ) (po : ℤ → Bool → ℕ) (Z : ℤ → Bool) (q : ℤ) : List ℕ :=
  (List.range 7).map fun t : ℕ => po (q + N * (t : ℤ)) (Z (q + N * (t : ℤ)))

/-- The new field. -/
def nw (po : ℤ → Bool → ℕ) (Z : ℤ → Bool) (U : ℕ) (q : ℤ) : Bool := decide (U < po q (Z q))

theorem wn_nw (N : ℕ) (po : ℤ → Bool → ℕ) (Z : ℤ → Bool) (q : ℤ) (U : ℕ) :
    wdOf (un N po Z q) U = wn N (nw po Z U) q := by
  rw [wd_testBit_sum (fun i => nw po Z U (q + N * i)) 0]
  · simp [un, wn]
  · intro t ht
    have ht' : t < 7 := by simpa [un] using ht
    have : (un N po Z q).getD t 0 = po (q + N * (t : ℤ)) (Z (q + N * (t : ℤ))) := by
      simp [un, List.getD_eq_getElem?_getD, ht']
    rw [this, zero_add]; simp [nw]

theorem sum_blocks (f : ℤ → ℝ) (N : ℕ) (hN : 0 < N) (a : ℤ) (n : ℕ) :
    ∑ q ∈ Ico (a * N) ((a + n) * N), f q = ∑ k ∈ range N, ∑ r ∈ Ico a (a + n), f (k + N * r) := by
  rw [sum_comm, sum_int (fun r => ∑ k ∈ range N, f (k + N * r))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← sum_cat f (b := (a + n) * N) (by nlinarith) (by push_cast; nlinarith)]
    congr 1
    have : (a + ((n + 1 : ℕ) : ℤ)) * N = (a + n) * N + N := by push_cast; ring
    rw [this, sum_int]
    exact sum_congr rfl fun k _ => by congr 1; ring

theorem exists_bin {l : ℝ} {N k : ℕ} (hl : 0 < l) (hN : l * N = Real.log (17 / 10)) (hk : k < N) :
    ∃ e < 1024, tl e ≤ l * k ∧ l * k < tl (e + 1) := by
  have h0 : l * k < tl 1024 := by
    rw [tl_last, ← hN]; have : (k : ℝ) < N := by exact_mod_cast hk
    gcongr
  have hex : ∃ e, l * k < tl (e + 1) := ⟨1023, h0⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show l * k < tl (1023 + 1) from h0); omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, tl_zero]; positivity
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [not_lt, Nat.sub_add_cancel h] at this; exact this

/-- **The table on a geometric grid.** -/
theorem table_line : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : ℝ) (N : ℕ), 1 < θ → 0 < N → θ ^ N = 17 / 10 → ∃ po : ℤ → Bool → ℕ,
    (∀ q : ℤ, q < -(3 * N) → ∀ b, po q b = if b then 1024 else 0) ∧ (∀ q : ℤ, 4 * N ≤ q → ∀ b, po q b = 0) ∧
    ∀ (Z : ℤ → Bool) (Q : ℤ), (∀ q, Q ≤ q → Z q = false) → ∃ E : ℤ → ℝ,
      (∀ q, Pos dat (un N po Z q) (wn N Z q) (θ ^ q) (E q)) ∧
      (∀ q : ℤ, q < -(9 * N) → mean (un N po Z q) (br dat) - E q ≤ rq (θ ^ q)) ∧
      ∀ a b : ℕ, Q ≤ (4 + b) * N → 23754 / 1000000 - C * Real.log θ ≤
        Real.log θ * ∑ q ∈ Ico ((-9 - (a : ℤ)) * N) ((4 + b) * N),
          (θ ^ q) ^ (-p₀) * Gr dat (un N po Z q) (wn N Z q) (θ ^ q) (E q) := by
  obtain ⟨m, C, hm, hC, H⟩ := table_grid
  obtain ⟨hg, hv⟩ := statB_sound stat
  refine ⟨C, hC, fun θ N hθ hN hθN => ?_⟩
  have hθ0 : 0 < θ := by linarith
  have hl : 0 < Real.log θ := Real.log_pos hθ
  have hlN : Real.log θ * N = Real.log (17 / 10) := by rw [← hθN, Real.log_pow]; ring
  choose! bi b1 b2 b3 using fun k (hk : k < N) => exists_bin (k := k) hl hlN hk
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  -- residues and rows
  let k : ℤ → ℕ := fun q => (q % N).toNat
  have hk : ∀ q, ((k q : ℕ) : ℤ) = q % N := fun q => Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne')
  have hkN : ∀ q, k q < N := fun q => by
    have := Int.emod_lt_of_pos q hNz; have := hk q; omega
  have hkr : ∀ (i : ℕ) (r : ℤ), i < N → k (i + N * r) = i ∧ ((i : ℤ) + N * r) / N = r := fun i r hi => by
    have h1 : ((i : ℤ) + N * r) % N = i := by
      rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
    refine ⟨by have := hk (i + N * r); omega, ?_⟩
    rw [Int.add_mul_ediv_left _ _ hNz.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hq : ∀ q, q = k q + N * (q / N) := fun q => by rw [hk]; exact (Int.emod_add_mul_ediv q N).symm
  let po : ℤ → Bool → ℕ := fun q b => pol (bi (k q)) (q / N) b
  have hpo : ∀ (i : ℕ) (r : ℤ) (b : Bool), i < N → po (i + N * r) b = pol (bi i) r b := fun i r b hi => by
    simp only [po]; rw [(hkr i r hi).1, (hkr i r hi).2]
  refine ⟨po, fun q h b => ?_, fun q h b => ?_, fun Z Q hZ => ?_⟩
  · have : q / N < -3 := by rw [Int.ediv_lt_iff_lt_mul hNz]; linarith
    simp only [po, pol]; rw [ite_eq_left this]
  · have : 4 ≤ q / N := by rw [Int.le_ediv_iff_mul_le hNz]; linarith
    simp only [po, pol]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  let β : ℕ → ℤ → Bool := fun i r => Z (i + N * r)
  have hceil : ∀ r : ℤ, -(-Q / N) ≤ r ↔ Q ≤ r * N := fun r => by
    rw [neg_le, Int.le_ediv_iff_mul_le hNz, neg_mul, neg_le_neg_iff]
  have hβ : ∀ i < N, ∀ r, -(-Q / N) ≤ r → β i r = false := fun i hi r hr => by
    refine hZ _ ?_
    have h2 := (hceil r).1 hr
    have : (N : ℤ) * r = r * N := mul_comm _ _
    omega
  have hx : ∀ i < N, xr (bi i) 0 ≤ θ ^ i ∧ θ ^ i ≤ xr (bi i + 1) 0 := fun i hi => by
    have e : ∀ e : ℕ, Real.exp (tl e) = xr e 0 := fun e => by
      unfold tl xr; rw [Real.exp_log (by positivity), zpow_zero, mul_one]
    have e2 : Real.exp (Real.log θ * i) = θ ^ i := by rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hθ0]
    rw [← e, ← e, ← e2]
    exact ⟨Real.exp_le_exp.2 (b2 i hi), Real.exp_le_exp.2 (b3 i hi).le⟩
  have key := fun i (hi : i < N) => bin_all hg hv (b1 i hi) (hm _ (b1 i hi)) (hx i hi).1 (hx i hi).2 (β i) (hβ i hi)
  choose! E₁ hE1 hE2 hE3 using key
  -- translation
  have tw : ∀ i < N, ∀ r : ℤ, wn N Z (i + N * r) = wd (β i) r := fun i hi r => by
    unfold wn wd
    refine sum_congr rfl fun t _ => ?_
    simp only [β]; rw [show (i : ℤ) + N * r + N * t = i + N * (r + t) by ring]
  have tu : ∀ i < N, ∀ r : ℤ, un N po Z (i + N * r) = uz (bi i) (β i) r := fun i hi r => by
    unfold un uz
    refine List.map_congr_left fun t _ => ?_
    rw [show (i : ℤ) + N * r + N * t = i + N * (r + t) by ring, hpo i _ _ hi]
  have tx : ∀ (i : ℕ) (r : ℤ), θ ^ ((i : ℤ) + N * r) = θ ^ i * s₀ ^ r := fun i r => by
    rw [zpow_add₀ hθ0.ne', zpow_natCast, zpow_mul, zpow_natCast, hθN]
  refine ⟨fun q => E₁ (k q) (q / N), fun q => ?_, fun q h => ?_, fun a b hQ => ?_⟩
  · have hi := hkN q
    have h1 := hE1 _ hi (q / N)
    rw [← tu _ hi, ← tw _ hi, ← tx, ← hq q] at h1; exact h1
  · have hi := hkN q
    have h1 := hE2 _ hi (q / N) (by rw [Int.ediv_lt_iff_lt_mul hNz]; linarith)
    rw [← tu _ hi, ← tx, ← hq q] at h1; exact h1
  · have hS2 := H (Real.log θ) N (fun i => ∑ r ∈ Ico (-9 - (a : ℤ)) (4 + b), (θ ^ i * s₀ ^ r) ^ (-p₀)
      * Gr dat (uz (bi i) (β i) r) (wd (β i) r) (θ ^ i * s₀ ^ r) (E₁ i r)) hl hlN ?_
    · refine hS2.trans (le_of_eq ?_)
      congr 1
      have h2 := sum_blocks (fun q => (θ ^ q) ^ (-p₀) * Gr dat (un N po Z q) (wn N Z q) (θ ^ q) (E₁ (k q) (q / N)))
        N hN (-9 - (a : ℤ)) (a + 13 + b)
      have e : -9 - (a : ℤ) + ((a + 13 + b : ℕ) : ℤ) = 4 + b := by push_cast; ring
      rw [e] at h2
      rw [h2]
      refine sum_congr rfl fun i hi => sum_congr rfl fun r _ => ?_
      have hi := mem_range.1 hi
      rw [tu i hi, tw i hi, tx, (hkr i r hi).1, (hkr i r hi).2]
    · intro e he i i1 i2
      by_cases hi : i < N
      · have : bi i = e := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have := tl_mono (show bi i + 1 ≤ e from h); linarith [b3 i hi]
          · have := tl_mono (show e + 1 ≤ bi i from h); linarith [b2 i hi]
        rw [← this]
        exact hE3 i hi a b ((hceil _).2 hQ)
      · exfalso
        have h1 : (N : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
        have h2 := tl_mono (show e + 1 ≤ 1024 from he)
        rw [tl_last, ← hlN] at h2
        have : Real.log θ * N ≤ Real.log θ * i := by gcongr
        linarith

end Lower.Fix
