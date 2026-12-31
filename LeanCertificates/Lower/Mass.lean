import LeanCertificates.Lower.Window
import LeanCertificates.Lower.Domin

/-! # The restart law on a window: total mass, and a sharp product lower bound -/

open Finset

namespace Lower

/-- A wide window carries almost all of the restart density. -/
theorem window_mass {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ θ : ℝ, 1 < θ → ∀ (W : ℕ) (z : ℝ), 0 < z → z * θ ^ (W + 1) = 1 → 2 ≤ θ ^ W →
      ∀ a b : ℕ, B * θ ^ a ≤ θ ^ W → B * θ ^ W ≤ θ ^ b → b ≤ 2 * W + 1 →
        (1 - ε) * FF p θ z (2 * W + 1) ≤ ∑ i ∈ Ico a b, oo p θ z (i + 1) := by
  set g := rq 1 * (1 - 2 ^ (-p)) with hg
  have h2p : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr1 := rq_pos one_pos
  have hg0 : 0 < g := mul_pos hr1 (by linarith)
  have hg1 : g ≤ 1 := by
    have := rq_le_one (x := 1)
    have h3 : (0 : ℝ) < 2 ^ (-p) := by positivity
    rw [hg]; nlinarith
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨B₀, hB01, hB0⟩ : ∃ B : ℝ, 1 ≤ B ∧ B ^ (-p) ≤ η * g := by
    refine ⟨(η * g) ^ (-(1 / p)), ?_, le_of_eq ?_⟩
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by nlinarith)
        (by have : 0 < 1 / p := by positivity
            linarith)
    · rw [← Real.rpow_mul (by positivity)]
      rw [show -(1 / p) * -p = 1 by field_simp, Real.rpow_one]
  refine ⟨B₀, hB01, fun θ hθ W z hz hzW hW3 a b ha hb hbP => ?_⟩
  have h0 : 0 < θ := by linarith
  set P := 2 * W + 1 with hPdef
  set F := FF p θ z P with hF
  have hF0 : 0 < F := FF_pos hθ hz (by omega)
  have hXW : Xg θ z W = 1 := hzW
  have hXr : ∀ m k : ℕ, Xg θ z m * θ ^ k = Xg θ z (m + k) := fun m k => by unfold Xg; ring
  have hXdiv : ∀ m : ℕ, Xg θ z m = θ ^ m / θ ^ W := by
    intro m
    have h1 : Xg θ z m * θ ^ W = Xg θ z W * θ ^ m := by rw [hXr, hXr, add_comm]
    rw [hXW, one_mul] at h1
    rw [← h1]; field_simp
  set δ := 1 - θ ^ (-p) with hδ
  have hθp : θ ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hθ (by linarith)
  have hδ0 : 0 < δ := by linarith
  have hoo : ∀ m, 0 ≤ oo p θ z m := fun m => (oo_pos hθ hz m).le
  have T1 : g ≤ δ * F := by
    have h1 : ∑ m ∈ Ico W P, rq 1 * Xg θ z m ^ (-p) ≤ F := by
      rw [hF, FF, ← sum_range_add_sum_Ico _ (by omega : W ≤ P)]
      have h2 : 0 ≤ ∑ i ∈ range W, oo p θ z (i + 1) := sum_nonneg fun i _ => hoo _
      have h3 : ∑ m ∈ Ico W P, rq 1 * Xg θ z m ^ (-p) ≤ ∑ m ∈ Ico W P, oo p θ z (m + 1) := by
        refine sum_le_sum fun m hm => ?_
        rw [oo_succ, mul_comm]
        refine mul_le_mul_of_nonneg_left (rq_mono ?_) (Real.rpow_nonneg (Xg_pos hθ hz m).le _)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hm).1
        rw [← hXr, hXW, one_mul]; exact one_le_pow₀ hθ.le
      linarith
    have h4 : ∀ M, W ≤ M → δ * ∑ m ∈ Ico W M, Xg θ z m ^ (-p) = 1 - Xg θ z M ^ (-p) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp [hXW]
      | succ M hM ih =>
        rw [sum_Ico_succ_top hM, mul_add, ih, Xg_succ, Real.mul_rpow h0.le (Xg_pos hθ hz M).le, hδ]; ring
    have h5 : Xg θ z P ^ (-p) ≤ 2 ^ (-p) := by
      refine Real.rpow_le_rpow_of_nonpos (by norm_num) ?_ (by linarith)
      rw [show P = W + (W + 1) by omega, ← hXr, hXW, one_mul, pow_succ]; nlinarith
    calc g ≤ rq 1 * (1 - Xg θ z P ^ (-p)) := by rw [hg]; gcongr
      _ = δ * ∑ m ∈ Ico W P, rq 1 * Xg θ z m ^ (-p) := by rw [← h4 P (by omega), ← mul_sum]; ring
      _ ≤ _ := by gcongr
  have hb1 : B₀ ≤ Xg θ z b := by rw [hXdiv, le_div_iff₀ (by positivity)]; exact hb
  have ha1 : B₀ * Xg θ z a ≤ 1 := by rw [hXdiv, mul_div_assoc', div_le_one (by positivity)]; exact ha
  have T2 : ∑ m ∈ Ico b P, oo p θ z (m + 1) ≤ η * F := by
    have h1 := tail_high (p := p) hθ hz hbP
    have h2 : Xg θ z b ^ (-p) ≤ B₀ ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hb1 (by linarith)
    refine le_of_mul_le_mul_left ?_ hδ0
    calc _ ≤ η * g := h1.trans (h2.trans hB0)
      _ ≤ η * (δ * F) := by gcongr
      _ = _ := by ring
  have hδθ : δ ≤ θ ^ 2 - 1 := by
    have h1 : θ⁻¹ ≤ θ ^ (-p) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hθ.le (by linarith)
    have h2 : 1 - θ⁻¹ ≤ θ - 1 := by
      have : θ⁻¹ * θ = 1 := inv_mul_cancel₀ h0.ne'
      nlinarith
    rw [hδ]; nlinarith
  have T3 : ∑ m ∈ range a, oo p θ z (m + 1) ≤ η * F := by
    have hX := Xg_pos hθ hz a
    have hX1 : Xg θ z a ≤ 1 := by nlinarith
    have h1 := tail_low (p := p) hp1 hθ hz hX1
    have h2 : Xg θ z a ^ 2 ≤ B₀ ^ (-p) := by
      have h3 : Xg θ z a ≤ B₀⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; linarith
      have h4 : B₀⁻¹ ≤ B₀ ^ (-p) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hB01 (by linarith)
      nlinarith
    have h5 : 0 ≤ ∑ m ∈ range a, oo p θ z (m + 1) := sum_nonneg fun m _ => hoo _
    refine le_of_mul_le_mul_left ?_ hδ0
    calc _ ≤ (θ ^ 2 - 1) * ∑ m ∈ range a, oo p θ z (m + 1) := by gcongr
      _ ≤ η * g := h1.trans (h2.trans hB0)
      _ ≤ η * (δ * F) := by gcongr
      _ = _ := by ring
  have hab : a ≤ b := by
    have h1 : θ ^ a ≤ θ ^ b := by
      have h1 : θ ^ a ≤ B₀ * θ ^ a := le_mul_of_one_le_left (by positivity) hB01
      have h2 : θ ^ W ≤ B₀ * θ ^ W := le_mul_of_one_le_left (by positivity) hB01
      linarith
    exact (pow_le_pow_iff_right₀ hθ).1 h1
  have e : F = ∑ i ∈ range a, oo p θ z (i + 1) + ∑ i ∈ Ico a b, oo p θ z (i + 1)
      + ∑ i ∈ Ico b P, oo p θ z (i + 1) := by
    rw [sum_range_add_sum_Ico _ hab, sum_range_add_sum_Ico _ hbP]; rfl
  have : (1 - ε) * F = F - 2 * (η * F) := by rw [hη]; ring
  linarith

/-- The independent part of a jump from `x`. The parameters are lower bounds `lv j` for the modes
`j < J` and `lb` for all others. -/
noncomputable def uf (J : ℕ) (lv : ℕ → ℝ) (lb x : ℝ) : ℝ :=
  lb * rq x + ∑ j ∈ range J, (lv j - lb) * (cc x j / Hq x)

/-- Modes together. -/
theorem kap_ge {p θ z : ℝ} {P n i J : ℕ} {lv : ℕ → ℝ} {lb c : ℝ} (hθ : 1 < θ) (hz : 0 < z)
    (h1 : ∀ j < J, lv j * c ≤ Ed (θ⁻¹ ^ (j + 3)) (yy p θ z P) n)
    (h2 : ∀ j, J ≤ j → lb * c ≤ Ed (θ⁻¹ ^ (j + 3)) (yy p θ z P) n) :
    uf J lv lb (Xg θ z i) * c ≤ kap p θ z P i n := by
  have hx := Xg_pos hθ hz i
  set x := Xg θ z i
  have hH := Hq_pos x
  have s2 : HasSum (fun j => (lb * (cc x j / Hq x) + if j < J then (lv j - lb) * (cc x j / Hq x) else 0) * c)
      (uf J lv lb x * c) := by
    refine HasSum.mul_right c (HasSum.add ?_ ?_)
    · have := ((cc_sum x).div_const (Hq x)).mul_left lb
      rwa [mul_div_cancel_left₀ _ hH.ne'] at this
    · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range J)
        (f := fun j => if j < J then (lv j - lb) * (cc x j / Hq x) else 0) (fun j hj => by simp_all)
      rwa [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)] at this
  refine hasSum_le (fun j => ?_) s2 (kap_hasSum p θ z P i n)
  have hc : 0 ≤ cc x j / Hq x := div_nonneg (cc_nonneg hx.le j) hH.le
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left (h1 j h) hc
    linarith
  · have := mul_le_mul_of_nonneg_left (h2 j (not_lt.1 h)) hc
    linarith

end Lower
