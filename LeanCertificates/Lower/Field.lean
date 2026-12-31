import LeanCertificates.Lower.TabLine

/-! # Averages over finitely many fields, and summation by parts -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

/-! ### Averages -/

/-- Average of `g` over a finite list of fields. -/
noncomputable def av (S : List (ℤ → Bool)) (g : (ℤ → Bool) → ℝ) : ℝ := (S.map g).sum / S.length

section
variable {S : List (ℤ → Bool)}

theorem av_mono (S : List (ℤ → Bool)) {f g : (ℤ → Bool) → ℝ} (h : ∀ Z ∈ S, f Z ≤ g Z) : av S f ≤ av S g := by
  unfold av; exact div_le_div_of_nonneg_right (sum_map_le S h) (by positivity)

theorem av_congr (S : List (ℤ → Bool)) {f g : (ℤ → Bool) → ℝ} (h : ∀ Z ∈ S, f Z = g Z) : av S f = av S g := by
  unfold av; rw [List.map_congr_left h]

theorem av_add (S : List (ℤ → Bool)) (f g : (ℤ → Bool) → ℝ) : av S (fun Z => f Z + g Z) = av S f + av S g := by
  unfold av; rw [List.sum_map_add]; ring

theorem av_sub (S : List (ℤ → Bool)) (f g : (ℤ → Bool) → ℝ) : av S (fun Z => f Z - g Z) = av S f - av S g := by
  unfold av; rw [sum_map_sub']; ring

theorem av_mul (S : List (ℤ → Bool)) (c : ℝ) (f : (ℤ → Bool) → ℝ) : av S (fun Z => c * f Z) = c * av S f := by
  unfold av; rw [List.sum_map_mul_left]; ring

theorem av_mul' (S : List (ℤ → Bool)) (c : ℝ) (f : (ℤ → Bool) → ℝ) : av S (fun Z => f Z * c) = av S f * c := by
  unfold av; rw [List.sum_map_mul_right]; ring

theorem av_const (hS : S ≠ []) (c : ℝ) : av S (fun _ => c) = c := by
  unfold av
  have : (S.length : ℝ) ≠ 0 := by
    have := List.length_pos_of_ne_nil hS; positivity
  simp; field_simp

theorem av_sum {ι : Type*} (S : List (ℤ → Bool)) (A : Finset ι) (f : ι → (ℤ → Bool) → ℝ) :
    av S (fun Z => ∑ i ∈ A, f i Z) = ∑ i ∈ A, av S (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [av]
  | insert a A ha ih => simp only [sum_insert ha, av_add, ih]

theorem le_av (hS : S ≠ []) {c : ℝ} {f : (ℤ → Bool) → ℝ} (h : ∀ Z ∈ S, c ≤ f Z) : c ≤ av S f := by
  rw [← av_const hS c]; exact av_mono S h

theorem av_le (hS : S ≠ []) {c : ℝ} {f : (ℤ → Bool) → ℝ} (h : ∀ Z ∈ S, f Z ≤ c) : av S f ≤ c := by
  rw [← av_const hS c]; exact av_mono S h
end

/-- Every field is replaced by its 1024 updates. -/
def upd (po : ℤ → Bool → ℕ) (S : List (ℤ → Bool)) : List (ℤ → Bool) :=
  S.flatMap fun Z => (List.range 1024).map (nw po Z)

theorem upd_ne {po : ℤ → Bool → ℕ} {S : List (ℤ → Bool)} (h : S ≠ []) : upd po S ≠ [] := by
  obtain ⟨Z, l, rfl⟩ := List.exists_cons_of_ne_nil h
  intro h0
  have := congrArg List.length h0
  simp [upd] at this

theorem av_upd (po : ℤ → Bool → ℕ) (S : List (ℤ → Bool)) (g : (ℤ → Bool) → ℝ) :
    av (upd po S) g = av S fun Z => (∑ U ∈ range 1024, g (nw po Z U)) / 1024 := by
  unfold av upd
  rw [sum_flatMap]
  have e1 : ((S.flatMap fun Z => (List.range 1024).map (nw po Z)).length : ℝ) = 1024 * S.length := by
    induction S with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.length_append]; push_cast; rw [ih]; simp; ring
  rw [e1]
  have e2 : ∀ Z, (((List.range 1024).map (nw po Z)).map g).sum = ∑ U ∈ range 1024, g (nw po Z U) := fun Z => by
    rw [List.map_map, list_range_sum]; rfl
  simp only [e2]
  rw [show (S.map fun Z => (∑ U ∈ range 1024, g (nw po Z U)) / 1024).sum
      = (S.map fun Z => ∑ U ∈ range 1024, g (nw po Z U)).sum / 1024 by
    simp only [div_eq_mul_inv, List.sum_map_mul_right]]
  rw [div_div]

theorem mean_un (N : ℕ) (po : ℤ → Bool → ℕ) (Z : ℤ → Bool) (q : ℤ) (g : ℕ → ℝ) :
    mean (un N po Z q) g = (∑ U ∈ range 1024, g (wn N (nw po Z U) q)) / 1024 := by
  unfold mean; rw [sum_congr rfl fun U _ => by rw [wn_nw]]

/-! ### Words -/

theorem wn_wd (N : ℕ) (Z : ℤ → Bool) (q : ℤ) (i : ℤ) : wn N Z (q + N * i) = wd (fun i => Z (q + N * i)) i := by
  unfold wn wd
  exact sum_congr rfl fun t _ => by rw [show q + N * i + N * (t : ℤ) = q + N * (i + t) by ring]

theorem wn_lt (N : ℕ) (Z : ℤ → Bool) (q : ℤ) : wn N Z q < 128 := by
  have := wn_wd N Z q 0; rw [mul_zero, add_zero] at this; rw [this]; exact wd_lt _ _

theorem wn_zero {N : ℕ} {Z : ℤ → Bool} {q : ℤ} (h : ∀ t : ℕ, t < 7 → Z (q + N * t) = false) : wn N Z q = 0 := by
  unfold wn; exact sum_eq_zero fun t ht => by rw [h t (mem_range.1 ht)]; simp

theorem br_wn (D : Dat) (N : ℕ) (Z : ℤ → Bool) (q : ℤ) :
    br D (wn N Z q) = Cr D (wn N Z q) - 27 / 10 * Rr * Cr D (wn N Z (q + N)) + 17 / 10 * Rr ^ 2 * Cr D (wn N Z (q + 2 * N)) := by
  have h0 := wn_wd N Z q 0
  have h1 := wn_wd N Z q 1
  have h2 := wn_wd N Z q 2
  rw [mul_zero, add_zero] at h0
  rw [mul_one] at h1
  rw [mul_comm (N : ℤ) 2] at h2
  obtain ⟨s1, s2⟩ := wd_shift (fun i => Z (q + N * i)) 0
  rw [zero_add] at s1 s2
  have c1 : Cr D (wn N Z q / 2) = Cr D (wn N Z (q + N)) := by unfold Cr; rw [h0, h1, s1]
  have c2 : Cr D (wn N Z q / 4) = Cr D (wn N Z (q + 2 * N)) := by unfold Cr; rw [h0, h2, s2, Nat.mod_mod]
  unfold br; rw [c1, c2]

/-! ### Summation by parts -/

theorem sum_shift (h : ℤ → ℝ) {a b : ℤ} {M : ℕ} (hab : a + M ≤ b) (h1 : ∀ q, q < a + M → h q = 0)
    (h2 : ∀ q, b ≤ q → h q = 0) : ∑ q ∈ Ico a b, h (q + M) = ∑ q ∈ Ico a b, h q := by
  have e1 : ∑ q ∈ Ico a b, h (q + M) = ∑ q ∈ Ico (a + M) (b + M), h q := by
    rw [← sum_image (s := Ico a b) (g := fun q => q + (M : ℤ)) (f := h) fun x _ y _ hxy => by simpa using hxy]
    congr 1; ext q; simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro hq; exact ⟨q - M, by omega, by ring⟩
  rw [e1, ← sum_cat h (show a + M ≤ b from hab) (show b ≤ b + M by omega), ← sum_cat h (show a ≤ a + M by omega) hab,
    sum_eq_zero fun q hq => h2 q (mem_Ico.1 hq).1, sum_eq_zero (s := Ico a (a + M)) fun q hq => h1 q (mem_Ico.1 hq).2]
  ring

theorem Rr_pos : 0 < Rr := by unfold Rr; positivity

theorem rpow_shift {θ : ℝ} {N : ℕ} (hθ : 0 < θ) (hN : θ ^ N = 17 / 10) (q : ℤ) :
    (θ ^ (q + N)) ^ (-p₀) = Rr * (θ ^ q) ^ (-p₀) := by
  unfold Rr
  rw [← Real.mul_rpow (by norm_num) (by positivity), zpow_add₀ hθ.ne', zpow_natCast, hN, mul_comm]

/-- **Summation by parts.** -/
theorem sbp {θ : ℝ} {N : ℕ} (hθ : 0 < θ) (hN : θ ^ N = 17 / 10) (D : Dat) (h0 : D.c.getD 0 0 = 0) (Z : ℤ → Bool)
    (f : ℤ → ℝ) {a b : ℤ} (hab : a + 2 * N ≤ b) (h1 : ∀ q, q < a + 9 * N → Z q = false) (h2 : ∀ q, b ≤ q → Z q = false) :
    ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * (br D (wn N Z q) * f q)
      = ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * (Cr D (wn N Z q) * (f q - 27 / 10 * f (q - N) + 17 / 10 * f (q - 2 * N))) := by
  have c0 : Cr D 0 = 0 := by simp [Cr, h0]
  have z1 : ∀ q, q < a + 2 * N → Cr D (wn N Z q) = 0 := fun q hq => by
    rw [wn_zero, c0]; intro t ht; refine h1 _ ?_
    have h3 : (N : ℤ) * t ≤ N * 6 := by gcongr; omega
    linarith
  have z2 : ∀ q, b ≤ q → Cr D (wn N Z q) = 0 := fun q hq => by
    rw [wn_zero, c0]; intro t ht; refine h2 _ ?_
    have : (0 : ℤ) ≤ N * t := by positivity
    linarith
  have s1 := sum_shift (fun q => (θ ^ q) ^ (-p₀) * (Cr D (wn N Z q) * f (q - N))) (a := a) (b := b) (M := N) (by omega)
    (fun q hq => by simp only [z1 q (by omega)]; ring) (fun q hq => by simp only [z2 q hq]; ring)
  have s2 := sum_shift (fun q => (θ ^ q) ^ (-p₀) * (Cr D (wn N Z q) * f (q - 2 * N))) (a := a) (b := b) (M := 2 * N)
    (by push_cast; omega) (fun q hq => by push_cast at hq; simp only [z1 q (by omega)]; ring)
    (fun q hq => by simp only [z2 q hq]; ring)
  have e : ∀ q, (θ ^ q) ^ (-p₀) * (br D (wn N Z q) * f q) = (θ ^ q) ^ (-p₀) * (Cr D (wn N Z q) * f q)
      - 27 / 10 * ((θ ^ (q + N)) ^ (-p₀) * (Cr D (wn N Z (q + N)) * f (q + N - N)))
      + 17 / 10 * ((θ ^ (q + (2 * N : ℕ))) ^ (-p₀) * (Cr D (wn N Z (q + (2 * N : ℕ))) * f (q + (2 * N : ℕ) - 2 * N))) := by
    intro q
    have e2 : (θ ^ (q + (2 * N : ℕ))) ^ (-p₀) = Rr ^ 2 * (θ ^ q) ^ (-p₀) := by
      rw [show q + ((2 * N : ℕ) : ℤ) = q + N + N by push_cast; ring, rpow_shift hθ hN, rpow_shift hθ hN]; ring
    rw [e2, rpow_shift hθ hN, br_wn, show q + (N : ℤ) - N = q by ring, show q + ((2 * N : ℕ) : ℤ) - 2 * N = q by push_cast; ring,
      show q + ((2 * N : ℕ) : ℤ) = q + 2 * N by push_cast; ring]
    ring
  rw [sum_congr rfl fun q _ => e q, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, s1, s2, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

theorem Dr_zpow {θ : ℝ} {N : ℕ} (hθ : 0 < θ) (hN : θ ^ N = 17 / 10) (q : ℤ) :
    Dr (θ ^ q) = Real.log (Hq (θ ^ q)) - 27 / 10 * Real.log (Hq (θ ^ (q - N))) + 17 / 10 * Real.log (Hq (θ ^ (q - 2 * N))) := by
  unfold Dr
  have e1 : θ ^ (q - (N : ℤ)) = θ ^ q / (17 / 10) := by rw [zpow_sub₀ hθ.ne', zpow_natCast, hN]
  have e2 : θ ^ (q - 2 * (N : ℤ)) = θ ^ q / (17 / 10) ^ 2 := by
    rw [zpow_sub₀ hθ.ne', mul_comm, zpow_mul, zpow_natCast, hN]; norm_num
  rw [e1, e2]

end Lower.Fix
