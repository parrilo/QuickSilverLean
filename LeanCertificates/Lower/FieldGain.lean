import LeanCertificates.Lower.FieldStep

/-! # The potential with fields gains at every large step -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

attribute [local irreducible] dat mean

/-- Mean density. -/
noncomputable def rh (N : ℕ) (S : List (ℤ → Bool)) (q : ℤ) : ℝ := av S fun Z => 1 + br dat (wn N Z q)
/-- Mean field potential. -/
noncomputable def Bh (N : ℕ) (S : List (ℤ → Bool)) (q : ℤ) : ℝ := av S fun Z => Fr dat (wn N Z q)
/-- Integrand of the potential. -/
noncomputable def pt' (N : ℕ) (S : List (ℤ → Bool)) (F : ℤ → ℝ) (q : ℤ) : ℝ :=
  rh N S q * Real.log (F q) - rh N S q * Real.log (rh N S q) + Bh N S q

theorem rh_bd (N : ℕ) {S : List (ℤ → Bool)} (hS : S ≠ []) (q : ℤ) : 1 / 2 ≤ rh N S q ∧ rh N S q ≤ 3 / 2 := by
  constructor
  · exact le_av hS fun Z _ => by have := (br_bd glob (wn_lt N Z q)).1; linarith
  · exact av_le hS fun Z _ => by have := (br_bd glob (wn_lt N Z q)).2; linarith

theorem rh_upd (N : ℕ) (po : ℤ → Bool → ℕ) (S : List (ℤ → Bool)) (q : ℤ) :
    rh N (upd po S) q = av S fun Z => 1 + mean (un N po Z q) (br dat) := by
  unfold rh; rw [av_upd]
  refine av_congr S fun Z _ => ?_
  rw [mean_un, sum_add_distrib]; simp; ring

theorem Bh_upd (N : ℕ) (po : ℤ → Bool → ℕ) (S : List (ℤ → Bool)) (q : ℤ) :
    Bh N (upd po S) q = av S fun Z => mean (un N po Z q) (Fr dat) := by
  unfold Bh; rw [av_upd]
  exact av_congr S fun Z _ => by rw [mean_un]

/-- Least crossing probability above the low rows. -/
noncomputable def rz : ℝ := rq ((17 / 10) ^ (-9 : ℤ))
theorem rz_pos : 0 < rz := rq_pos (by positivity)

section
variable {C θ : ℝ} {N : ℕ} {po : ℤ → Bool → ℕ}

/-- Summation by parts for the updated fields. -/
theorem sbp_mean (h : Pol C θ N po) (hθ : 1 < θ) (hθN : θ ^ N = 17 / 10) {Z : ℤ → Bool} {a b Q : ℤ}
    (h1 : ∀ q, q < a + 9 * N → Z q = false) (ha : a ≤ -(12 * N)) (hQ : 4 * N ≤ Q) (hb : Q + N ≤ b) (f : ℤ → ℝ) :
    ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * (mean (un N po Z q) (br dat) * f q)
      = ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * (mean (un N po Z q) (Cr dat)
          * (f q - 27 / 10 * f (q - N) + 17 / 10 * f (q - 2 * N))) := by
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hU : ∀ U ∈ range 1024, _ := fun U hU => sbp (N := N) (by linarith : 0 < θ) hθN dat glob.c0' (nw po Z U) f
    (a := a) (b := b) (by linarith)
    (fun q hq => by rw [nw_low h (mem_range.1 hU) (by linarith)]; exact h1 q hq) (fun q hq => nw_high h (by linarith))
  have e := sum_congr rfl hU
  rw [sum_comm, sum_comm (s := range 1024) (t := Ico a b) (f := fun U q => (θ ^ q) ^ (-p₀) *
    (Cr dat (wn N (nw po Z U) q) * (f q - 27 / 10 * f (q - N) + 17 / 10 * f (q - 2 * N))))] at e
  have g : ∀ (g : ℕ → ℝ) (c : ℤ → ℝ), ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * (mean (un N po Z q) g * c q)
      = (∑ q ∈ Ico a b, ∑ U ∈ range 1024, (θ ^ q) ^ (-p₀) * (g (wn N (nw po Z U) q) * c q)) / 1024 := by
    intro g c
    rw [Finset.sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [mean_un, ← mul_sum, ← sum_mul]; ring
  rw [g, g, e]

set_option maxHeartbeats 2000000 in
/-- **One large step, for one old field.** -/
theorem one_field (h : Pol C θ N po) (hθ : 1 < θ) (hN : 0 < N) (hθN : θ ^ N = 17 / 10) {Z : ℤ → Bool} {a b Q : ℤ}
    (h1 : ∀ q, q < a + 9 * N → Z q = false) (h2 : ∀ q, Q ≤ q → Z q = false)
    (ha : a ≤ -(12 * N)) (hQ : 4 * N ≤ Q) (hb : Q + N ≤ b)
    {π : ℤ → ℤ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {F G ρ ρ' : ℤ → ℝ}
    (hF : ∀ q ∈ Ico a b, 0 < F q) (hG : ∀ q ∈ Ico a b, 0 < G q)
    (hρ : ∀ q ∈ Ico a b, 0 < ρ q) (hρ' : ∀ q ∈ Ico a b, 0 < ρ' q)
    (row : ∀ i ∈ Ico a b, ∑ j ∈ Ico a b, π i j = rq (θ ^ i))
    (col : ∀ j ∈ Ico a b, ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * π i j = (θ ^ j) ^ (-p₀) * rq (θ ^ j))
    (low : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, ul (θ ^ i) * ((θ ^ j) ^ (-p₀) * rq (θ ^ j))
      ≤ π i j * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i))
    (mass : 877 / 1000 * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i) ≤ ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * ul (θ ^ i)) :
    ∑ j ∈ Ico a b, (θ ^ j) ^ (-p₀) * ((1 + br dat (wn N Z j)) * (Real.log (F j) - Real.log (ρ j)))
      + (23754 / 1000000 - C * Real.log θ) / Real.log θ
      - ∑ j ∈ Ico a b, (θ ^ j) ^ (-p₀) * (mean (un N po Z j) (br dat) * Real.log (Hq (θ ^ j)))
      + ∑ j ∈ Ico a b, (θ ^ j) ^ (-p₀) * (Fr dat (wn N Z j) - mean (un N po Z j) (Fr dat))
      - σ * (2 / rz) * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i)
      + (∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (1 + mean (un N po Z i) (br dat))
        - ∑ j ∈ Ico a b, (1 + br dat (wn N Z j)) / ρ j * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (ρ' i / G i) *
          (((if i = j then 1 - rq (θ ^ i) else 0) + (1 + σ)⁻¹ * π i j) * F j))
      ≤ ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * ((1 + mean (un N po Z i) (br dat)) * (Real.log (G i) - Real.log (ρ' i))) := by
  have hθ0 : 0 < θ := by linarith
  have hl := Real.log_pos hθ
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨E, e1, e2, e3⟩ := table_window h hθ hN h1 h2 ha hQ hb
  simp only [Pos] at e1
  have hX : ∀ q : ℤ, 0 < θ ^ q := fun q => by positivity
  have hn : ∀ q : ℤ, 0 < (θ ^ q) ^ (-p₀) := fun q => by positivity
  have hr : ∀ q : ℤ, 0 < rq (θ ^ q) := fun q => rq_pos (hX q)
  have hne : (Ico a b).Nonempty := ⟨a, by rw [mem_Ico]; constructor <;> linarith⟩
  set R := ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * rq (θ ^ i) with hR
  have hR0 : 0 < R := sum_pos (fun i _ => mul_pos (hn i) (hr i)) hne
  set M := ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * ul (θ ^ i) with hM
  have hlb : 877 / 1000 ≤ M / R := by rw [le_div_iff₀ hR0]; exact mass
  have hlb0 : 0 < M / R := by linarith
  have hu : ∀ q : ℤ, 0 < ul (θ ^ q) := fun q => by have := (ul_bounds (hX q).le).1; have := hr q; linarith
  have hw : ∀ q : ℤ, (dat.fr : ℝ) / 1000 * rq (θ ^ q) ≤ M / R * rq (θ ^ q) := fun q => by
    rw [glob.fr]; push_cast; exact mul_le_mul_of_nonneg_right hlb (hr q).le
  have hfr0 : ∀ q : ℤ, 0 < (dat.fr : ℝ) / 1000 * rq (θ ^ q) := fun q => by
    rw [glob.fr]; have := hr q; positivity
  have b0 : ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * br dat (wn N Z q) = 0 := by
    have := sbp hθ0 hθN dat glob.c0' Z (fun _ => 1) (a := a) (b := b) (by linarith) h1 (fun q hq => h2 q (by linarith))
    norm_num at this; exact this
  have a0 : ∑ q ∈ Ico a b, (θ ^ q) ^ (-p₀) * mean (un N po Z q) (br dat) = 0 := by
    have := sbp_mean h hθ hθN h1 ha hQ hb (fun _ => 1)
    norm_num at this; exact this
  have hmm : ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * ul (θ ^ i) = ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (M / R * rq (θ ^ i)) := by
    calc _ = M / R * R := (div_mul_cancel₀ _ hR0.ne').symm
      _ = _ := by rw [hR, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hp1 : ∀ i ∈ Ico a b, 0 ≤ 1 - rq (θ ^ i) + E i := fun i _ => (e1 i).1
  have hp2 : ∀ i ∈ Ico a b, 0 < ul (θ ^ i) + (mean (un N po Z i) (br dat) - E i) := fun i _ => (e1 i).2.1
  have hpos : ∀ i ∈ Ico a b, 0 < M / R * rq (θ ^ i) + (br dat (wn N Z i) - E i) := fun i _ =>
    lt_of_lt_of_le (e1 i).2.2 (add_le_add (hw i) le_rfl)
  have key := couple_scaled (A := Ico a b) (N := fun q => (θ ^ q) ^ (-p₀)) (q := fun q => 1 - rq (θ ^ q))
    (r := fun q => rq (θ ^ q)) (u := fun q => ul (θ ^ q)) (w := fun q => M / R * rq (θ ^ q))
    (a := fun q => mean (un N po Z q) (br dat)) (b := fun q => br dat (wn N Z q)) (e := E) (F := F) (G := G) (ρ := ρ) (ρ' := ρ')
    (κ := π) (lam := (1 + σ)⁻¹) (by positivity) (fun i _ => hn i)
    (fun i _ => by rw [one_sub_rq]; exact div_pos (Real.exp_pos _) (Hq_pos _)) (fun i _ => by ring)
    (fun i _ => hu i) (fun i _ => mul_pos hlb0 (hr i)) hF hG hρ hρ'
    (fun i _ => by have := (br_bd glob (wn_lt N Z i)).1; linarith) row col
    hmm
    (fun i hi j hj => by
      have k := mul_le_mul_of_nonneg_left (low i hi j hj) (mul_pos (hn i) hlb0).le
      calc _ = (θ ^ i) ^ (-p₀) * (M / R) * (ul (θ ^ i) * ((θ ^ j) ^ (-p₀) * rq (θ ^ j))) := by ring
        _ ≤ _ := k
        _ = (θ ^ i) ^ (-p₀) * π i j * (M / R * R) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hR0.ne'])
    (a0.trans b0.symm) hp1 hp2
    hpos
  -- the cost of the scaling
  have hlog : -σ ≤ Real.log (1 + σ)⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + σ); linarith
  have hlog0 : Real.log (1 + σ)⁻¹ ≤ 0 := by
    rw [Real.log_inv]; have := Real.log_nonneg (by linarith : 1 ≤ 1 + σ); linarith
  have hloss : ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (rq (θ ^ i) + (br dat (wn N Z i) - E i)) ≤ 2 / rz * R := by
    have e4 : ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (rq (θ ^ i) + (br dat (wn N Z i) - E i))
        = ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (rq (θ ^ i) + (mean (un N po Z i) (br dat) - E i)) := by
      have : ∀ g : ℤ → ℝ, ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (rq (θ ^ i) + (g i - E i))
          = ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (rq (θ ^ i) - E i) + ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * g i := fun g => by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [this, this, a0, b0]
    rw [e4, hR, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hn i).le
    have r0 := hr i
    have r1 := rq_le_one (x := θ ^ i)
    have z0 := rz_pos
    have z1 : rz ≤ 1 := rq_le_one
    by_cases hi : i < -(9 * N)
    · have := e2 i hi
      have : 2 ≤ 2 / rz := by rw [le_div_iff₀ z0]; linarith
      nlinarith
    · have k1 : rz ≤ rq (θ ^ i) := by
        refine rq_mono ?_
        have : ((17 : ℝ) / 10) ^ (-9 : ℤ) = θ ^ (-(9 * N : ℤ)) := by
          rw [← hθN, ← zpow_natCast, ← zpow_mul]; congr 1; ring
        rw [this]; exact zpow_le_zpow_right₀ hθ.le (not_lt.1 hi)
      have k2 : 2 ≤ 2 / rz * rq (θ ^ i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ z0]; linarith
      have k3 : mean (un N po Z i) (br dat) ≤ 1 / 2 := by
        rw [mean_un, div_le_iff₀ (by norm_num)]
        refine (sum_le_sum fun U _ => (br_bd glob (wn_lt N (nw po Z U) i)).2).trans ?_
        simp; norm_num
      have := (e1 i).1
      linarith
  have hloss' : -(σ * (2 / rz) * R) ≤ Real.log (1 + σ)⁻¹
      * ∑ i ∈ Ico a b, (θ ^ i) ^ (-p₀) * (rq (θ ^ i) + (br dat (wn N Z i) - E i)) := by
    have k1 := mul_le_mul_of_nonpos_left hloss hlog0
    have k2 : 0 ≤ 2 / rz * R := by have := rz_pos; positivity
    have k3 := mul_le_mul_of_nonneg_right hlog k2
    linarith
  -- the table
  have htab : (23754 / 1000000 - C * Real.log θ) / Real.log θ ≤ ∑ q ∈ Ico a b,
      (θ ^ q) ^ (-p₀) * Gr dat (un N po Z q) (wn N Z q) (θ ^ q) (E q) := by
    rw [div_le_iff₀ hl]; linarith
  have hsbp := sbp_mean h hθ hθN h1 ha hQ hb (fun q => Real.log (Hq (θ ^ q)))
  have hterm : ∀ j ∈ Ico a b, (θ ^ j) ^ (-p₀) * ((1 + br dat (wn N Z j)) * (Real.log (F j) - Real.log (ρ j)))
      + (θ ^ j) ^ (-p₀) * Gr dat (un N po Z j) (wn N Z j) (θ ^ j) (E j)
      - (θ ^ j) ^ (-p₀) * (mean (un N po Z j) (Cr dat) * (Real.log (Hq (θ ^ j)) - 27 / 10 * Real.log (Hq (θ ^ (j - N)))
          + 17 / 10 * Real.log (Hq (θ ^ (j - 2 * N)))))
      + (θ ^ j) ^ (-p₀) * (Fr dat (wn N Z j) - mean (un N po Z j) (Fr dat))
      ≤ (θ ^ j) ^ (-p₀) * ((1 + br dat (wn N Z j)) * (Real.log (F j) - Real.log (ρ j)) + per 1 (br dat (wn N Z j))
        - per (1 - rq (θ ^ j)) (E j) - per (ul (θ ^ j)) (mean (un N po Z j) (br dat) - E j)
        - per (M / R * rq (θ ^ j)) (br dat (wn N Z j) - E j)) := by
    intro j _
    have k1 := per_anti (hfr0 j) (hw j) (e1 j).2.2.le
    rw [← Dr_zpow hθ0 hθN]
    unfold Gr
    have := mul_le_mul_of_nonneg_left k1 (hn j).le
    linarith
  have hT := sum_le_sum hterm
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← hsbp] at hT
  linarith

end

end Lower.Fix
