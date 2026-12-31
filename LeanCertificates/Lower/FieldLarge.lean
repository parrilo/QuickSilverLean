import LeanCertificates.Lower.FieldPot
import LeanCertificates.Lower.Large

/-! # The potential with fields on the grid of rates -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

attribute [local irreducible] dat mean

/-! ### Moving the fields -/

def sh (m : ℤ) (Z : ℤ → Bool) : ℤ → Bool := fun q => Z (q + m)

theorem wn_sh (N : ℕ) (m : ℤ) (Z : ℤ → Bool) (q : ℤ) : wn N (sh m Z) q = wn N Z (q + m) := by
  unfold wn sh; exact sum_congr rfl fun t _ => by rw [show q + N * (t : ℤ) + m = q + m + N * t by ring]

theorem av_map (m : ℤ) (S : List (ℤ → Bool)) (g : (ℤ → Bool) → ℝ) :
    av (S.map (sh m)) g = av S fun Z => g (sh m Z) := by
  unfold av; rw [List.map_map, List.length_map]; rfl

theorem pt_sh (N : ℕ) (m : ℤ) (S : List (ℤ → Bool)) (F : ℤ → ℝ) (q : ℤ) :
    pt' N (S.map (sh m)) (fun q => F (q + m)) q = pt' N S F (q + m) := by
  unfold pt' rh Bh; simp only [av_map, wn_sh]

theorem supp_sh {S : List (ℤ → Bool)} {a b : ℤ} (h : Supp S a b) (m : ℤ) : Supp (S.map (sh m)) (a - m) (b - m) := by
  intro Z hZ q hq
  obtain ⟨Z₀, h0, rfl⟩ := List.mem_map.1 hZ
  exact h Z₀ h0 _ (by omega)

/-! ### The potential -/

/-- The potential of the values `a` at the rates `θ^(j-n)`, with fields `S`. -/
noncomputable def VV (θ : ℝ) (N n : ℕ) (S : List (ℤ → Bool)) (a : ℕ → ℝ) : ℝ :=
  Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) * pt' N S (fun y => a (y + n).toNat) ((j : ℤ) - n)

/-- The exact action of a step of length about `θ^(-m)` on arrays. -/
noncomputable def TL (θ z D ε : ℝ) (W n m : ℕ) (a : ℕ → ℝ) : ℕ → ℝ := fun j =>
  Hq (Xg θ z (W - n - m + j)) * Real.exp (-ε) * ((1 - rq (Xg θ z (W - n - m + j))) * a j
    + ∑ j' ∈ range (2 * n + 1), kap p₀ θ z (2 * W + 1) (W - n - m + j) (W - n - m + j') / D * a j')

theorem log_scale (N : ℕ) (S : List (ℤ → Bool)) (F : ℤ → ℝ) (ε : ℝ) {q : ℤ} (hF : 0 < F q) :
    pt' N S (fun q => Real.exp (-ε) * F q) q = pt' N S F q - ε * rh N S q := by
  unfold pt'; rw [Real.log_mul (Real.exp_pos _).ne' hF.ne', Real.log_exp]; ring

theorem pt_congr (N : ℕ) (S : List (ℤ → Bool)) {F G : ℤ → ℝ} {q : ℤ} (h : F q = G q) : pt' N S F q = pt' N S G q := by
  unfold pt'; rw [h]

set_option maxHeartbeats 2000000 in
/-- **A large step increases the potential.** -/
theorem pot_large {C θ z D ε τ : ℝ} {N n m W : ℕ} {po : ℤ → Bool → ℕ} (h : Pol C θ N po) (hθ : 1 < θ) (hN : 0 < N)
    (hθN : θ ^ N = 17 / 10) (hz : 0 < z) (hzW : z * θ ^ (W + 1) = 1) (hnW : 2 * n < W) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hmn : m + 16 * N ≤ n) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hok : WindowOK p₀ θ z (1 / 4 ^ 16) τ D (2 * W + 1) (Ico (W - n - m) (W - n - m + (2 * n + 1))))
    (hul : ∀ i ∈ Ico (W - n - m) (W - n - m + (2 * n + 1)), ∀ j ∈ Ico (W - n - m) (W - n - m + (2 * n + 1)),
      ul (Xg θ z i) * (Xg θ z j ^ (-p₀) * rq (Xg θ z j)) ≤ (1 - τ) * (kap p₀ θ z (2 * W + 1) i j / D)
        * ∑ i ∈ Ico (W - n - m) (W - n - m + (2 * n + 1)), Xg θ z i ^ (-p₀) * rq (Xg θ z i))
    (hmass : 877 / 1000 * ∑ i ∈ Ico (W - n - m) (W - n - m + (2 * n + 1)), Xg θ z i ^ (-p₀) * rq (Xg θ z i)
      ≤ ∑ i ∈ Ico (W - n - m) (W - n - m + (2 * n + 1)), Xg θ z i ^ (-p₀) * ul (Xg θ z i))
    {S : List (ℤ → Bool)} (hS : S ≠ []) (hsup : Supp S (-n + 9 * N) (n - 12 * N)) {a : ℕ → ℝ}
    (ha : ∀ j ∈ range (2 * n + 1), 0 < a j) :
    ∃ S' : List (ℤ → Bool), S' ≠ [] ∧ Supp S' (-n + 9 * N) (n - 12 * N) ∧
      VV θ N n S a + ((θ ^ m)⁻¹) ^ p₀ * (∑ j ∈ range (2 * n + 1), Real.log θ * gg p₀ (-(Real.log θ * (n + m)) + Real.log θ * j)
        + 23754 / 1000000 - C * Real.log θ - 4 * τ / (1 / 4 ^ 16) * (2 / rz) * (4 / p₀)) - ε * (3 / 2) * EN p₀ θ n
        ≤ VV θ N n S' (TL θ z D ε W n m a) := by
  have hθ0 : 0 < θ := by linarith
  have hl := Real.log_pos hθ
  set l := Real.log θ with hldef
  set a₀ := W - n - m with ha₀
  set P := 2 * W + 1 with hP
  have hXp : ∀ i, 0 < Xg θ z i := Xg_pos hθ hz
  -- the two index sets
  have hXq : ∀ q : ℤ, -(W : ℤ) ≤ q → Xg θ z (q + W).toNat = θ ^ q := fun q hq => by
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q + W by omega)
    have h1 : (q + W).toNat = i := by omega
    have h2 : q = (i : ℤ) - W := by omega
    rw [h1, h2, zpow_sub₀ hθ0.ne', zpow_natCast, zpow_natCast]
    unfold Xg
    have h3 : z * θ ^ W * θ = 1 := by rw [← hzW, pow_succ]; ring
    have h4 : z * θ ^ (i + 1) = z * θ ^ W * θ * (θ ^ i / θ ^ W) := by rw [pow_succ]; field_simp
    rw [h4, h3, one_mul]
  set A := Ico (-((n : ℤ) + m)) (n - m + 1) with hA
  have hmemA : ∀ q ∈ A, -(W : ℤ) ≤ q ∧ (q + W).toNat ∈ Ico a₀ (a₀ + (2 * n + 1)) := fun q hq => by
    rw [hA, mem_Ico] at hq; rw [mem_Ico]; omega
  have reA : ∀ f : ℤ → ℝ, ∑ q ∈ A, f q = ∑ j ∈ range (2 * n + 1), f ((j : ℤ) - n - m) := fun f => by
    have := sum_int f (-((n : ℤ) + m)) (2 * n + 1)
    rw [hA, show (n : ℤ) - m + 1 = -((n : ℤ) + m) + ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, this]
    exact sum_congr rfl fun j _ => by congr 1; ring
  have reN : ∀ g : ℕ → ℝ, ∑ q ∈ A, g (q + W).toNat = ∑ i ∈ Ico a₀ (a₀ + (2 * n + 1)), g i := fun g => by
    rw [reA, sum_Ico_eq_sum_range]
    refine sum_congr (by congr 1; omega) fun j hj => ?_
    congr 1; omega
  -- the repaired kernel
  have hne : (Ico a₀ (a₀ + (2 * n + 1))).Nonempty := ⟨a₀, by simp⟩
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hkap0 : ∀ i j, 0 ≤ kap p₀ θ z P i j / D := fun i j => div_nonneg (sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (Mk_pos hu0 hu1 (hXp i) k).le (Hq_pos _).le)
      (yy_pos (by norm_num) (by norm_num) hθ hz (by omega) _).le) (by linarith)
  obtain ⟨π, p0, p1, p2, p3, p4⟩ := repair' hne (N := fun i => Xg θ z i ^ (-p₀)) (r := fun i => rq (Xg θ z i))
    (κ := fun i j => kap p₀ θ z P i j / D) (τ := τ) (c := 1 / 4 ^ 16) (fun i _ => Real.rpow_pos_of_pos (hXp i) _)
    (fun i _ => rq_pos (hXp i)) (fun i _ j _ => hkap0 i j) hτ hτ1 (by positivity) hok.row1 hok.row2 hok.col1 hok.col2 hok.low
  set σ := 4 * τ / (1 / 4 ^ 16) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set R := ∑ i ∈ Ico a₀ (a₀ + (2 * n + 1)), Xg θ z i ^ (-p₀) * rq (Xg θ z i) with hR
  have hR' : ∑ i ∈ A, (θ ^ i) ^ (-p₀) * rq (θ ^ i) = R := by
    rw [hR, ← reN]; exact sum_congr rfl fun q hq => by rw [hXq q (hmemA q hq).1]
  have hR0 : 0 ≤ R := sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hXp i).le _) (rq_nonneg (hXp i).le)
  let F : ℤ → ℝ := fun q => a (q + m + n).toNat
  let κ : ℤ → ℤ → ℝ := fun i j => kap p₀ θ z P (i + W).toNat (j + W).toNat / D
  let G : ℤ → ℝ := fun i => (1 - rq (θ ^ i)) * F i + ∑ j ∈ A, κ i j * F j
  have hF : ∀ q ∈ A, 0 < F q := fun q hq => ha _ (by rw [hA, mem_Ico] at hq; rw [mem_range]; omega)
  have hG : ∀ q ∈ A, 0 < G q := fun q hq => add_pos_of_pos_of_nonneg
    (mul_pos (by rw [one_sub_rq]; exact div_pos (Real.exp_pos _) (Hq_pos _)) (hF q hq))
    (sum_nonneg fun j hj => mul_nonneg (hkap0 _ _) (hF j hj).le)
  have key := field_step h hθ hN hθN (S := S.map (sh m)) (by simpa using hS) (a := -((n : ℤ) + m)) (b := n - m + 1)
    (Q := n - 12 * N - m) (by
      have := supp_sh hsup m
      rwa [show -(n : ℤ) + 9 * N - m = -((n : ℤ) + m) + 9 * N by ring] at this)
    (by omega) (by omega) (by omega) (κ := κ) (π := fun i j => π (i + W).toNat (j + W).toNat) hσ0 (F := F) (G := G) hF hG
    (fun i hi => by
      rw [← hA, reN fun j => π (i + W).toNat j, p1 _ (hmemA i hi).2, hXq i (hmemA i hi).1])
    (fun j hj => by
      have h1 := p2 _ (hmemA j hj).2
      rw [hXq j (hmemA j hj).1, ← reN fun i => Xg θ z i ^ (-p₀) * π i (j + W).toNat] at h1
      rw [← h1]; exact sum_congr rfl fun i hi => by rw [hXq i (hmemA i hi).1])
    (fun i hi j hj => by
      have h1 := hul _ (hmemA i hi).2 _ (hmemA j hj).2
      rw [hXq i (hmemA i hi).1, hXq j (hmemA j hj).1] at h1
      rw [← hA, hR']
      exact h1.trans (mul_le_mul_of_nonneg_right (p4 _ (hmemA i hi).2 _ (hmemA j hj).2) hR0))
    (by
      rw [← hA, hR']; refine hmass.trans (le_of_eq ?_)
      rw [← reN]; exact sum_congr rfl fun q hq => by rw [hXq q (hmemA q hq).1])
    (fun i hi j hj => p3 _ (hmemA i hi).2 _ (hmemA j hj).2) (fun i _ => le_rfl)
  rw [← hA, hR'] at key
  set S₁ := upd po (S.map (sh m)) with hS₁
  have hS₁n : S₁ ≠ [] := upd_ne (by simpa using hS)
  have hsup₁ : Supp S₁ (-(n : ℤ) + 9 * N - m) (n - 12 * N - m) := supp_upd h (supp_sh hsup m) (by omega) (by omega)
  refine ⟨S₁.map (sh (-m)), by simpa using hS₁n, ?_, ?_⟩
  · have := supp_sh hsup₁ (-m)
    rwa [show -(n : ℤ) + 9 * N - m - -m = -n + 9 * N by ring, show (n : ℤ) - 12 * N - m - -m = n - 12 * N by ring] at this
  -- translate the three sums
  set h' := (θ ^ m)⁻¹ with hh'
  have hh'0 : 0 < h' := by positivity
  have hhp : 0 < h' ^ p₀ := Real.rpow_pos_of_pos hh'0 _
  have hzp : ∀ j : ℕ, θ ^ ((j : ℤ) - n - m) = vr θ n j * h' := fun j => by
    rw [zpow_sub₀ hθ0.ne', zpow_sub₀ hθ0.ne', zpow_natCast, zpow_natCast, zpow_natCast]; rfl
  have hpw : ∀ j : ℕ, h' ^ p₀ * (θ ^ ((j : ℤ) - n - m)) ^ (-p₀) = vr θ n j ^ (-p₀) := fun j => by
    rw [hzp, Real.mul_rpow (vr_pos hθ0 n j).le hh'0.le, Real.rpow_neg hh'0.le]
    field_simp
  have scale : ∀ f : ℤ → ℝ, h' ^ p₀ * (l * ∑ q ∈ A, (θ ^ q) ^ (-p₀) * f q)
      = l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) * f ((j : ℤ) - n - m) := fun f => by
    rw [reA, mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, hpw]
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hl.le) hhp.le
  have E1 : VV θ N n S a = h' ^ p₀ * (l * ∑ q ∈ A, (θ ^ q) ^ (-p₀) * pt' N (S.map (sh m)) F q) := by
    rw [scale]; unfold VV
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have := pt_sh N m S (fun y => a (y + n).toNat) ((j : ℤ) - n - m)
    rw [show (j : ℤ) - n - m + m = j - n by ring] at this
    rw [← this]
  have E2 : VV θ N n (S₁.map (sh (-m))) (TL θ z D ε W n m a)
      = h' ^ p₀ * (l * ∑ q ∈ A, (θ ^ q) ^ (-p₀) * pt' N S₁ (fun q => Hq (θ ^ q) * G q) q)
        - ε * (l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) * rh N S₁ ((j : ℤ) - n - m)) := by
    rw [scale]; unfold VV
    rw [mul_left_comm ε, ← mul_sub, mul_sum _ _ ε, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have h1 := pt_sh N (-m) S₁ (fun q => TL θ z D ε W n m a (q + m + n).toNat) ((j : ℤ) - n)
    rw [show (j : ℤ) - n + -m = j - n - m by ring] at h1
    have h2 : (fun q : ℤ => TL θ z D ε W n m a (q + -m + m + n).toNat) = fun y : ℤ => TL θ z D ε W n m a (y + n).toNat := by
      funext y; congr 1; ring_nf
    rw [h2] at h1
    rw [h1]
    have hqA : (j : ℤ) - n - m ∈ A := by rw [hA, mem_Ico]; omega
    have h3 : TL θ z D ε W n m a ((j : ℤ) - n - m + m + n).toNat
        = Real.exp (-ε) * (Hq (θ ^ ((j : ℤ) - n - m)) * G ((j : ℤ) - n - m)) := by
      have e1 : ((j : ℤ) - n - m + m + n).toNat = j := by omega
      have e2 : ((j : ℤ) - n - m + W).toNat = a₀ + j := by omega
      have e3 := hXq ((j : ℤ) - n - m) (hmemA _ hqA).1
      rw [e2] at e3
      simp only [G, F, κ]
      rw [e1, e2, reA]
      unfold TL
      rw [← ha₀, e3]
      have e4 : ∀ j' : ℕ, kap p₀ θ z P (a₀ + j) ((j' : ℤ) - n - m + W).toNat / D * a ((j' : ℤ) - n - m + m + n).toNat
          = kap p₀ θ z P (a₀ + j) (a₀ + j') / D * a j' := fun j' => by
        rw [show ((j' : ℤ) - n - m + W).toNat = a₀ + j' by omega, show ((j' : ℤ) - n - m + m + n).toNat = j' by omega]
      simp only [e4]; ring
    rw [pt_congr N S₁ (G := fun q => Real.exp (-ε) * (Hq (θ ^ q) * G q)) h3,
      log_scale N S₁ (fun q => Hq (θ ^ q) * G q) ε (mul_pos (Hq_pos _) (hG _ hqA))]
    ring
  have E3 : h' ^ p₀ * (l * ∑ q ∈ A, (θ ^ q) ^ (-p₀) * Real.log (Hq (θ ^ q)))
      = h' ^ p₀ * ∑ j ∈ range (2 * n + 1), l * gg p₀ (-(l * (n + m)) + l * j) := by
    congr 1
    rw [reA, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e7 : θ ^ ((j : ℤ) - n - m) = Real.exp (-(l * (n + m)) + l * j) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hθ0]; congr 1; push_cast; ring
    unfold gg; rw [e7, ← Real.exp_mul]; congr 3; ring
  have hrho : l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p₀) * rh N S₁ ((j : ℤ) - n - m) ≤ 3 / 2 * EN p₀ θ n := by
    unfold EN
    rw [mul_left_comm (3 / 2 : ℝ), mul_sum _ _ (3 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hl.le
    rw [mul_comm (3 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (rh_bd N hS₁n _).2 (Real.rpow_nonneg (vr_pos hθ0 n j).le _)
  have hcost : l * R ≤ 4 / p₀ := hok.cost
  have k2 : h' ^ p₀ * (σ * (2 / rz) * (l * R)) ≤ h' ^ p₀ * (σ * (2 / rz) * (4 / p₀)) := by
    have := rz_pos; gcongr
  have k3 := mul_le_mul_of_nonneg_left hrho hε
  have k4 : l * ((23754 / 1000000 - C * l) / l) = 23754 / 1000000 - C * l := by field_simp
  rw [E1, E2]
  have k5 : h' ^ p₀ * (l * (∑ q ∈ A, (θ ^ q) ^ (-p₀) * pt' N (S.map (sh m)) F q + ∑ q ∈ A, (θ ^ q) ^ (-p₀) * Real.log (Hq (θ ^ q))
      + (23754 / 1000000 - C * l) / l - σ * (2 / rz) * R))
      = h' ^ p₀ * (l * ∑ q ∈ A, (θ ^ q) ^ (-p₀) * pt' N (S.map (sh m)) F q)
        + h' ^ p₀ * (l * ∑ q ∈ A, (θ ^ q) ^ (-p₀) * Real.log (Hq (θ ^ q)))
        + h' ^ p₀ * (l * ((23754 / 1000000 - C * l) / l)) - h' ^ p₀ * (σ * (2 / rz) * (l * R)) := by ring
  rw [k5, k4, E3] at k
  linarith

end Lower.Fix
