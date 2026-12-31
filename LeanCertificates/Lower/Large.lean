import LeanCertificates.Lower.Cross
import LeanCertificates.Lower.Window
import LeanCertificates.Lower.Step

/-! # The potential gains at every large step -/

open Finset

namespace Lower

/-- Rates `θ^(j-n)`. -/
noncomputable def vr (θ : ℝ) (n j : ℕ) : ℝ := θ ^ j / θ ^ n
/-- The logarithmic potential. -/
noncomputable def EE (p θ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p) * Real.log (a j)
noncomputable def EN (p θ : ℝ) (n : ℕ) : ℝ := Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p)

/-- `a` is a lower bound for the values on the schedule `h` when `k` crossings are allowed. -/
def Bd (Y : List (ℝ × ℝ)) (η : ℝ) (L : ℕ) (δ θ : ℝ) (n k : ℕ) (h : List ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ j ∈ range (2 * n + 1), ∀ v s, vr θ n j ≤ v → v ≤ θ * vr θ n j → 0 ≤ s → s + h.sum ≤ 1 →
    a j ≤ Gv Y η L δ k v s h

theorem vr_pos {θ : ℝ} (hθ : 0 < θ) (n j : ℕ) : 0 < vr θ n j := by unfold vr; positivity

set_option maxHeartbeats 2000000 in
theorem large_step {p θ z η δ Λ V ε D μ B c τ G h₀ : ℝ} {n m W L : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (hθ : 1 < θ) (hθ2 : θ ≤ 2) (hz : 0 < z) (hzW : z * θ ^ (W + 1) = 1) (hnW : 2 * n < W)
    (hD1 : 1 ≤ D) (hD : ∑ m ∈ range (2 * W + 1), yy p θ z (2 * W + 1) m ≤ D)
    (hwin : ∀ a b : ℕ, W ≤ a + 2 * n → b ≤ W + 2 * n + 1 → B * θ ^ a ≤ θ ^ W → B * θ ^ W ≤ θ ^ b →
        WindowOK p θ z c τ D (2 * W + 1) (Ico a b)) (hc : 0 < c) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hδ : 0 < δ) (hΛ : η * L = Λ) (hV : 1 ≤ V) (hVΛ : 2 * V ≤ Λ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (e1 : 3 * V * (θ - 1) ≤ ε / 4) (e2 : η * (18 * Λ ^ 3) ≤ ε / 8)
    (e3 : η * (18 * V ^ 2 * Λ ^ 3) + V ^ 3 * δ ≤ ε / 8 * μ)
    (hμ : ∀ i < 2 * W + 1, ∀ k < 2 * W + 1, μ ≤ Mk θ⁻¹ (Xg θ z i) k)
    (hnV : θ ^ (n + 1) ≤ V) (hmn : m ≤ n) (hh1 : (θ ^ m)⁻¹ ≤ h₀) (hh2 : h₀ ≤ θ * (θ ^ m)⁻¹)
    (hh3 : h₀ ≤ 1) (hB1 : B ≤ θ ^ (n + m)) (hB2 : B ≤ θ ^ (n - m + 1))
    (hG : G ≤ ∑ j ∈ range (2 * n + 1), Real.log θ * gg p (-(Real.log θ * (n + m)) + Real.log θ * j))
    {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t) {a : ℕ → ℝ} (ha0 : ∀ j ∈ range (2 * n + 1), 0 < a j) :
    ∃ a' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a' j) ∧
      (∀ k, Bd (Yl p θ z (2 * W + 1)) η L δ θ n k h a →
        Bd (Yl p θ z (2 * W + 1)) η L δ θ n (k + 1) (h₀ :: h) a') ∧
      EE p θ n a + ((θ ^ m)⁻¹) ^ p * (G - 4 * τ / c * (4 / p)) - ε * EN p θ n ≤ EE p θ n a' := by
  have hθ0 : 0 < θ := by linarith
  set l := Real.log θ with hl
  have hl0 : 0 < l := Real.log_pos hθ
  set h' := (θ ^ m)⁻¹ with hh'
  have hh'0 : 0 < h' := by positivity
  set P := 2 * W + 1 with hP
  have hP0 : 0 < P := by omega
  set a₀ := W - n - m with ha₀
  set b₀ := a₀ + (2 * n + 1) with hb₀
  -- scaled rates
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
  have hreidx : ∀ f : ℕ → ℝ, ∑ i ∈ Ico a₀ b₀, f i = ∑ j ∈ range (2 * n + 1), f (a₀ + j) := by
    intro f; rw [sum_Ico_eq_sum_range]; congr 2; omega
  have hok := hwin a₀ b₀ (by omega) (by omega)
    (by calc _ ≤ θ ^ (n + m) * θ ^ a₀ := by gcongr
          _ = θ ^ W := by rw [← pow_add]; congr 1; omega)
    (by calc _ ≤ θ ^ (n - m + 1) * θ ^ W := by gcongr
          _ = θ ^ b₀ := by rw [← pow_add]; congr 1; omega)
  have hXp : ∀ i, 0 < Xg θ z i := Xg_pos hθ hz
  let A : ℕ → ℝ := fun i => a (i - a₀)
  let t : ℕ → ℝ := fun i => Hq (Xg θ z i) * Real.exp (-ε)
  let A' : ℕ → ℝ := fun i => t i * ((1 - rq (Xg θ z i)) * A i
        + ∑ j ∈ Ico a₀ b₀, kap p θ z P i j / D * A j)
  have hA0 : ∀ i ∈ Ico a₀ b₀, 0 < A i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := (hmem i).1 hi
    simpa [A] using ha0 j hj
  have ht0 : ∀ i, 0 < t i := fun i => mul_pos (Hq_pos _) (Real.exp_pos _)
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hkap0 : ∀ i j, 0 ≤ kap p θ z P i j / D := fun i j => div_nonneg (sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (Mk_pos hu0 hu1 (hXp i) k).le (Hq_pos _).le)
      (yy_pos hp hp1 hθ hz hP0 _).le) (by linarith)
  have hA'0 : ∀ i ∈ Ico a₀ b₀, 0 < A' i := by
    intro i hi
    refine mul_pos (ht0 i) (add_pos_of_pos_of_nonneg (mul_pos ?_ (hA0 i hi))
      (sum_nonneg fun j hj => mul_nonneg (hkap0 i j) (hA0 j hj).le))
    rw [one_sub_rq]; exact div_pos (Real.exp_pos _) (Hq_pos _)
  refine ⟨fun j => A' (a₀ + j), fun j hj => hA'0 _ ((hmem _).2 ⟨j, hj, rfl⟩), ?_, ?_⟩
  · intro k hk j hj v s hv1 hv2 hs hsum
    refine cross (V := V) (μ := μ) (h' := h') hp hp1 hθ hz hP0 hη hδ hΛ hV hVΛ hθ2 hε hε1 e1 e2 e3
      (fun i hi k hk => hμ i (by have := (mem_Ico.1 hi).2; omega) k (by omega)) hh'0 hh1 hh2 hh3 ?_
      (by omega : b₀ ≤ P) hD h0 (fun i hi => (hA0 i hi).le) ?_ (a₀ + j) ((hmem _).2 ⟨j, hj, rfl⟩) v s
      (by rw [hX']; exact hv1) (by rw [mul_div_assoc, hX']; exact hv2) hs hsum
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
  · have hne : (Ico a₀ b₀).Nonempty := ⟨a₀, by simp [hb₀]⟩
    have h1 := potential_step hne (N := fun i => Xg θ z i ^ (-p)) (r := fun i => rq (Xg θ z i)) (t := t)
      (a := A) (a' := A') (κ := fun i j => kap p θ z P i j / D)
      (fun i _ => Real.rpow_pos_of_pos (hXp i) _) (fun i _ => rq_pos (hXp i)) (fun i _ => rq_le_one)
      (fun i _ j _ => hkap0 i j) hτ hτ1 hc hok.row1 hok.row2 hok.col1 hok.col2 hok.low
      (fun i _ => ht0 i) hA0 (fun i _ => le_rfl)
    have h2 := hok.cost
    rw [hreidx fun i => Xg θ z i ^ (-p) * Real.log (t i), hreidx fun i => Xg θ z i ^ (-p) * Real.log (A i),
      hreidx fun i => Xg θ z i ^ (-p) * Real.log (A' i)] at h1
    set Nr := ∑ i ∈ Ico a₀ b₀, Xg θ z i ^ (-p) * rq (Xg θ z i)
    have hpw : ∀ j, h' ^ p * Xg θ z (a₀ + j) ^ (-p) = vr θ n j ^ (-p) := by
      intro j
      rw [hX, Real.mul_rpow (vr_pos hθ0 n j).le hh'0.le, Real.rpow_neg hh'0.le]
      have : h' ^ p ≠ 0 := (Real.rpow_pos_of_pos hh'0 p).ne'
      field_simp
    have hhp : 0 < h' ^ p := Real.rpow_pos_of_pos hh'0 p
    have c1 : ∀ f : ℕ → ℝ, h' ^ p * (l * ∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * f j)
        = l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p) * f j := by
      intro f
      rw [mul_left_comm, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [← mul_assoc, hpw]
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hl0.le) hhp.le
    have e4 : h' ^ p * (l * (∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * Real.log (t (a₀ + j))
        + ∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * Real.log (A (a₀ + j)) - 4 * τ / c * Nr))
        = h' ^ p * (l * ∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * Real.log (t (a₀ + j)))
          + h' ^ p * (l * ∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * Real.log (A (a₀ + j)))
          - h' ^ p * (4 * τ / c * (l * Nr)) := by ring
    rw [e4, c1 fun j => Real.log (A' (a₀ + j)), c1 fun j => Real.log (A (a₀ + j))] at h3
    have e5 : l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p) * Real.log (A (a₀ + j)) = EE p θ n a := by
      simp only [A, Nat.add_sub_cancel_left]; rfl
    rw [e5] at h3
    -- the gain
    have e6 : h' ^ p * (l * ∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * Real.log (t (a₀ + j)))
        = h' ^ p * ∑ j ∈ range (2 * n + 1), l * gg p (-(l * (n + m)) + l * j) - ε * EN p θ n := by
      have e7 : ∀ j, Xg θ z (a₀ + j) = Real.exp (-(l * (n + m)) + l * j) := by
        intro j
        have p1 : ∀ k : ℕ, Real.exp (l * k) = θ ^ k := fun k => by
          rw [mul_comm, Real.exp_natCast_mul, hl, Real.exp_log hθ0]
        rw [hX, Real.exp_add, Real.exp_neg, mul_add, Real.exp_add, p1, p1, p1]
        unfold vr; rw [hh']; field_simp
      have e8 : ∀ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p) * Real.log (t (a₀ + j))
          = gg p (-(l * (n + m)) + l * j) - ε * Xg θ z (a₀ + j) ^ (-p) := by
        intro j _
        simp only [t]
        rw [Real.log_mul (Hq_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
        unfold gg
        rw [← e7 j]
        have : Real.exp (-p * (-(l * (n + m)) + l * j)) = Xg θ z (a₀ + j) ^ (-p) := by
          rw [e7 j, ← Real.exp_mul]; congr 1; ring
        rw [this]; ring
      rw [sum_congr rfl e8, sum_sub_distrib, ← mul_sum, ← mul_sum]
      have e9 := c1 fun _ => 1
      simp only [mul_one] at e9
      have e10 : EN p θ n = h' ^ p * (l * ∑ j ∈ range (2 * n + 1), Xg θ z (a₀ + j) ^ (-p)) := e9.symm
      rw [e10]; ring
    rw [e6] at h3
    have h4 := mul_le_mul_of_nonneg_left hG hhp.le
    have h5 : h' ^ p * (4 * τ / c * (l * Nr)) ≤ h' ^ p * (4 * τ / c * (4 / p)) := by gcongr
    have e11 : EE p θ n (fun j => A' (a₀ + j))
        = l * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (-p) * Real.log (A' (a₀ + j)) := rfl
    rw [e11]
    linarith

/-- A small step only counts survivors. -/
theorem small_step {Y : List (ℝ × ℝ)} (hY : Law Y) {p θ η δ h₀ : ℝ} {n L : ℕ} (hθ : 1 < θ)
    (hη : 0 < η) (hL : 0 < L) (hδ : 0 < δ) (hh : 0 ≤ h₀) {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t)
    {a : ℕ → ℝ} (ha0 : ∀ j ∈ range (2 * n + 1), 0 < a j) :
    ∃ a' : ℕ → ℝ, (∀ j ∈ range (2 * n + 1), 0 < a' j) ∧
      (∀ k, Bd Y η L δ θ n (k + 1) h a → Bd Y η L δ θ n (k + 1) (h₀ :: h) a') ∧
      EE p θ n a - h₀ * (θ * (Real.log θ * ∑ j ∈ range (2 * n + 1), vr θ n j ^ (1 - p)))
        = EE p θ n a' := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨fun j => Real.exp (-(θ * vr θ n j * h₀)) * a j,
    fun j hj => mul_pos (Real.exp_pos _) (ha0 j hj), ?_, ?_⟩
  · intro k hk j hj v s hv1 hv2 hs hsum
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
  · unfold EE
    simp only [mul_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hv := vr_pos hθ0 n j
    rw [Real.log_mul (Real.exp_pos _).ne' (ha0 j hj).ne', Real.log_exp,
      show (1 - p : ℝ) = 1 + -p by ring, Real.rpow_add hv, Real.rpow_one]
    ring

end Lower
#print axioms Lower.large_step
#print axioms Lower.small_step
