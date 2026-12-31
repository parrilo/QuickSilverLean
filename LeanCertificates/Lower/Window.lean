import LeanCertificates.Lower.Restart

/-! # The restart kernel on a finite window of rates -/

open Finset

namespace Lower

section
variable {p θ z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) (hz : 0 < z)
include hθ hz

omit hθ hz in
theorem Xg_succ (m : ℕ) : Xg θ z (m + 1) = θ * Xg θ z m := by unfold Xg; ring

theorem oo_le_rpow (m : ℕ) : oo p θ z (m + 1) ≤ Xg θ z m ^ (-p) := by
  rw [oo_succ]
  have := Real.rpow_nonneg (Xg_pos hθ hz m).le (-p)
  nlinarith [rq_le_one (x := Xg θ z m)]

/-- Upper tail of the invariant weights. -/
theorem tail_high {b M : ℕ} (hbM : b ≤ M) :
    (1 - θ ^ (-p)) * ∑ m ∈ Ico b M, oo p θ z (m + 1) ≤ Xg θ z b ^ (-p) := by
  have h0 : 0 < θ := by linarith
  have key : (1 - θ ^ (-p)) * ∑ m ∈ Ico b M, Xg θ z m ^ (-p) = Xg θ z b ^ (-p) - Xg θ z M ^ (-p) := by
    induction M, hbM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM, mul_add, ih, Xg_succ, Real.mul_rpow h0.le (Xg_pos hθ hz M).le]; ring
  by_cases hd : 0 ≤ 1 - θ ^ (-p)
  · have := mul_le_mul_of_nonneg_left (sum_le_sum fun m (_ : m ∈ Ico b M) => oo_le_rpow (p := p) hθ hz m) hd
    have h2 := Real.rpow_nonneg (Xg_pos hθ hz M).le (-p)
    linarith
  · have h1 : 0 ≤ ∑ m ∈ Ico b M, oo p θ z (m + 1) := sum_nonneg fun m _ => (oo_pos hθ hz _).le
    have h2 := Real.rpow_nonneg (Xg_pos hθ hz b).le (-p)
    nlinarith

include hp1 in
/-- Lower tail of the invariant weights. -/
theorem tail_low {a : ℕ} (ha : Xg θ z a ≤ 1) :
    (θ ^ 2 - 1) * ∑ m ∈ range a, oo p θ z (m + 1) ≤ Xg θ z a ^ 2 := by
  have h0 : 0 < θ := by linarith
  have key : ∀ a, Xg θ z a ≤ 1 → (θ ^ 2 - 1) * ∑ m ∈ range a, oo p θ z (m + 1) ≤ Xg θ z a ^ 2 := by
    intro a
    induction a with
    | zero => intro _; simp; positivity
    | succ a ih =>
      intro h
      have hX := Xg_pos hθ hz a
      rw [Xg_succ] at h ⊢
      have h1 : Xg θ z a ≤ 1 := by nlinarith
      have h2 : oo p θ z (a + 1) ≤ Xg θ z a ^ 2 := by
        rw [oo_succ]
        have e : Xg θ z a ^ (-p) ≤ Xg θ z a ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hX h1 (by linarith)
        rw [Real.rpow_neg_one] at e
        calc _ ≤ (Xg θ z a)⁻¹ * Xg θ z a ^ 3 :=
              mul_le_mul e (rq_le_cube hX.le) (rq_nonneg hX.le) (by positivity)
          _ = _ := by field_simp
      rw [sum_range_succ, mul_add]
      have h3 := mul_le_mul_of_nonneg_left h2 (by nlinarith : 0 ≤ θ ^ 2 - 1)
      have := ih h1
      nlinarith
  exact key a ha

end

theorem partial_mul_Ico {x y : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) {K a b : ℕ}
    (hb : a + K < b) :
    (∑ k ∈ range (K + 1), x k) * ∑ m ∈ Ico a (b - K), y m
      ≤ ∑ j ∈ Ico a b, ∑ k ∈ range (j + 1), x k * y (j - k) := by
  let y' : ℕ → ℝ := fun m => if m ∈ Ico a (b - K) then y m else 0
  have hy' : ∀ m, 0 ≤ y' m := fun m => by simp only [y']; split_ifs; exacts [hy m, le_rfl]
  have hyy : ∀ m, y' m ≤ y m := fun m => by simp only [y']; split_ifs; exacts [le_rfl, hy m]
  have h := partial_mul_le hx hy' K (b - K - 1)
  rw [show K + (b - K - 1) + 1 = b by omega, show b - K - 1 + 1 = b - K by omega] at h
  have e : ∑ m ∈ range (b - K), y' m = ∑ m ∈ Ico a (b - K), y m := by
    simp only [y']
    rw [← sum_filter]
    congr 1; ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e] at h
  refine h.trans ?_
  rw [← sum_range_add_sum_Ico _ (by omega : a ≤ b)]
  have e2 : ∑ j ∈ range a, ∑ k ∈ range (j + 1), x k * y' (j - k) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun k _ => ?_
    have : ¬ (j - k ∈ Ico a (b - K)) := by simp only [mem_Ico, mem_range] at hj ⊢; omega
    simp only [y', this, ite_false, mul_zero]
  rw [e2, zero_add]
  exact sum_le_sum fun j _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hyy _) (hx _)

theorem exists_near {θ L : ℝ} (hθ : 1 < θ) (hθ2 : θ ≤ 2) (hL : 1 ≤ L) :
    ∃ K : ℕ, L ≤ θ ^ K ∧ θ ^ K ≤ 2 * L := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hL hθ
  refine ⟨n + 1, h2.le, ?_⟩
  rw [pow_succ]
  have : 0 ≤ θ ^ n := by positivity
  nlinarith

/-- Facts about the kernel `κ` on the window `A`. -/
structure WindowOK (p θ z c τ D : ℝ) (P : ℕ) (A : Finset ℕ) : Prop where
  row1 : ∀ i ∈ A, ∑ j ∈ A, kap p θ z P i j / D ≤ rq (Xg θ z i)
  row2 : ∀ i ∈ A, (1 - τ) * rq (Xg θ z i) ≤ ∑ j ∈ A, kap p θ z P i j / D
  col1 : ∀ j ∈ A, ∑ i ∈ A, Xg θ z i ^ (-p) * (kap p θ z P i j / D) ≤ Xg θ z j ^ (-p) * rq (Xg θ z j)
  col2 : ∀ j ∈ A, (1 - τ) * (Xg θ z j ^ (-p) * rq (Xg θ z j))
    ≤ ∑ i ∈ A, Xg θ z i ^ (-p) * (kap p θ z P i j / D)
  low : ∀ i ∈ A, ∀ j ∈ A, c * (rq (Xg θ z i) * (Xg θ z j ^ (-p) * rq (Xg θ z j)))
    ≤ kap p θ z P i j / D * ∑ i ∈ A, Xg θ z i ^ (-p) * rq (Xg θ z i)
  cost : Real.log θ * ∑ i ∈ A, Xg θ z i ^ (-p) * rq (Xg θ z i) ≤ 4 / p

set_option maxHeartbeats 4000000 in
theorem restart_window {p τ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ θ : ℝ, 1 < θ → θ ≤ 2 → ∀ Q : ℕ, ∃ (W : ℕ) (z D : ℝ), Q < W ∧ 0 < z ∧
      z * θ ^ (W + 1) = 1 ∧ 1 ≤ D ∧ ∑ m ∈ range (2 * W + 1), yy p θ z (2 * W + 1) m ≤ D ∧
      ∀ a b : ℕ, W ≤ a + Q → b ≤ W + Q + 1 → B * θ ^ a ≤ θ ^ W → B * θ ^ W ≤ θ ^ b →
        WindowOK p θ z (1 / 4 ^ 16) τ D (2 * W + 1) (Ico a b) := by
  set η := τ / 40 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 40 := by rw [hη]; linarith
  -- lower bound for `(1 - θ^(-p)) F`
  set g := rq 1 * (1 - 2 ^ (-p)) with hg
  have h2p : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr1 := rq_pos one_pos
  have hg0 : 0 < g := mul_pos hr1 (by linarith)
  have hg1 : g ≤ 1 := by
    have := rq_le_one (x := 1)
    have h3 : (0 : ℝ) < 2 ^ (-p) := by positivity
    rw [hg]; nlinarith
  -- the cut `L` for the overshoot and `B` for the window
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ 1 / L ≤ η := ⟨1 / η, by rw [le_div_iff₀ hη0]; linarith, by simp⟩
  obtain ⟨B₀, hB01, hB0⟩ : ∃ B : ℝ, 1 ≤ B ∧ B ^ (-p) ≤ η * g := by
    refine ⟨(η * g) ^ (-(1 / p)), ?_, le_of_eq ?_⟩
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by nlinarith)
        (by have : 0 < 1 / p := by positivity
            linarith)
    · rw [← Real.rpow_mul (by positivity)]
      rw [show -(1 / p) * -p = 1 by field_simp, Real.rpow_one]
  have hBB : B₀ ≤ B₀ * (2 * L) := by nlinarith
  refine ⟨B₀ * (2 * L), hB01.trans hBB, fun θ hθ hθ2 Q => ?_⟩
  have h0 : 0 < θ := by linarith
  have hu0 : 0 < θ⁻¹ := by positivity
  have hu1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  obtain ⟨K₂, hK2, hK4⟩ := exists_near hθ hθ2 (L := 2) (by norm_num)
  obtain ⟨K, hKL, hKL2⟩ := exists_near hθ hθ2 hL1
  set s := θ⁻¹ ^ 3 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
  have hsK : s ^ (K + 1) ≤ η := by
    have e : s ^ K = ((θ ^ K)⁻¹) ^ 3 := by rw [hs, ← pow_mul, mul_comm, pow_mul, inv_pow]
    have h4 : (θ ^ K)⁻¹ ≤ 1 / L := by rw [one_div]; exact inv_anti₀ (by linarith) hKL
    have h5 : 0 ≤ (θ ^ K)⁻¹ := by positivity
    have h6 : (θ ^ K)⁻¹ ≤ 1 := by linarith
    calc _ ≤ s ^ K := pow_le_pow_of_le_one hs0.le hs1.le (by omega)
      _ ≤ (θ ^ K)⁻¹ := by rw [e]; exact pow_le_of_le_one h5 h6 (by norm_num)
      _ ≤ η := h4.trans hL
  -- `W` is large
  set mQ := (θ ^ Q)⁻¹ * rq ((θ ^ Q)⁻¹) with hmQ
  have hQ0 : 0 < (θ ^ Q)⁻¹ := by positivity
  have hmQ0 : 0 < mQ := mul_pos hQ0 (rq_pos hQ0)
  have hlim : Filter.Tendsto (fun W : ℕ => (θ⁻¹ ^ 2) ^ (W + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ hu0.le hu1 (by norm_num))).comp (Filter.tendsto_add_atTop_nat 1)
  have hev := (hlim.eventually (ge_mem_nhds (by have : 0 < 1 - s := by linarith
                                                positivity : 0 < η * mQ * (1 - s)))).and
    ((tendsto_pow_atTop_atTop_of_one_lt hθ).eventually_ge_atTop 2)
  obtain ⟨W, ⟨hW1, hW2⟩, hW3⟩ := (hev.and (Filter.eventually_ge_atTop (Q + 2 * K₂ + 1))).exists
  set z := (θ ^ (W + 1))⁻¹ with hzdef
  have hz : 0 < z := by positivity
  have hzW : z * θ ^ (W + 1) = 1 := inv_mul_cancel₀ (by positivity)
  set P := 2 * W + 1 with hPdef
  have hP : 0 < P := by omega
  set F := FF p θ z P with hF
  have hF0 : 0 < F := FF_pos hθ hz hP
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
  have hy0 : ∀ m, 0 ≤ yy p θ z P m := fun m => yy_nonneg (K := 0) hp hp1 hθ hz hP m rfl
  have hyF : ∀ m, yy p θ z P m * F ≤ 9 * oo p θ z (m + 1) := yy_le hp hp1 hθ hz hP
  -- (T1) lower bound of `F`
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
  -- (T2) upper tails
  have T2 : ∀ b M : ℕ, b ≤ M → B₀ ≤ Xg θ z b → ∑ m ∈ Ico b M, oo p θ z (m + 1) ≤ η * F := by
    intro b M hbM hb
    have h1 := tail_high (p := p) hθ hz hbM
    have h2 : Xg θ z b ^ (-p) ≤ B₀ ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hb (by linarith)
    refine le_of_mul_le_mul_left ?_ hδ0
    calc _ ≤ η * g := h1.trans (h2.trans hB0)
      _ ≤ η * (δ * F) := by gcongr
      _ = _ := by ring
  -- (T3) lower tails
  have hδθ : δ ≤ θ ^ 2 - 1 := by
    have h1 : θ⁻¹ ≤ θ ^ (-p) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hθ.le (by linarith)
    have h2 : 1 - θ⁻¹ ≤ θ - 1 := by
      have : θ⁻¹ * θ = 1 := inv_mul_cancel₀ h0.ne'
      nlinarith
    rw [hδ]; nlinarith
  have T3 : ∀ a : ℕ, B₀ * Xg θ z a ≤ 1 → ∑ m ∈ range a, oo p θ z (m + 1) ≤ η * F := by
    intro a ha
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
  -- boundary term
  have hoo0 : oo p θ z 0 ≤ η * mQ * (1 - s) := by
    refine le_trans ?_ hW1
    have hz1 : z ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hθ.le)
    have e : z ^ (-p) ≤ z ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
    rw [Real.rpow_neg_one] at e
    unfold oo ph
    rw [pow_zero, mul_one]
    calc _ ≤ z⁻¹ * z ^ 3 := mul_le_mul e (rq_le_cube hz.le) (rq_nonneg hz.le) (by positivity)
      _ = z ^ 2 := by field_simp
      _ = _ := by rw [hzdef, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hooQ : ∀ m : ℕ, W ≤ m + Q → m ≤ W + Q → mQ ≤ oo p θ z (m + 1) := by
    intro m h1 h2
    have hX := Xg_pos hθ hz m
    have a1 : (θ ^ Q)⁻¹ ≤ Xg θ z m := by
      rw [hXdiv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hθ.le h1
    have a2 : Xg θ z m ≤ θ ^ Q := by
      rw [hXdiv, div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hθ.le (by omega)
    have a3 : (θ ^ Q)⁻¹ ≤ Xg θ z m ^ (-p) := by
      calc (θ ^ Q)⁻¹ = (θ ^ Q) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ (θ ^ Q) ^ (-p) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hθ.le) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hX a2 (by linarith)
    rw [oo_succ]
    exact mul_le_mul a3 (rq_mono a1) (rq_nonneg hQ0.le) (Real.rpow_nonneg hX.le _)
  have hbd : ∀ n : ℕ, W ≤ n + Q → n ≤ W + Q → s ^ (n + 1) * oo p θ z 0 ≤ η * oo p θ z (n + 1) := by
    intro n h1 h2
    calc _ ≤ 1 * oo p θ z 0 := by
          gcongr; exacts [hoo 0, pow_le_one₀ hs0.le hs1.le]
      _ ≤ η * mQ * (1 - s) := by rw [one_mul]; exact hoo0
      _ ≤ η * mQ * 1 := by gcongr; linarith
      _ ≤ _ := by rw [mul_one]; gcongr; exact hooQ n h1 h2
  -- mass of the restart law
  set Sy := ∑ m ∈ range P, yy p θ z P m with hSy
  have hconv : ∀ n, ∑ k ∈ range (n + 1), ff p θ z P k * yy p θ z P (n - k)
      = oo p θ z (n + 1) - s ^ (n + 1) * oo p θ z 0 := fun n => conv_y (ff_zero hθ hz hP) n
  have hSlow : 1 - η ≤ Sy := by
    have h1 := le_partial_mul (ff_nonneg (p := p) (P := P) hθ hz) hy0 (2 * W)
    rw [sum_congr rfl fun n _ => hconv n, sum_sub_distrib] at h1
    have h2 : ∑ m ∈ range (2 * W + 1), oo p θ z (m + 1) = F := rfl
    have h3 : ∑ m ∈ range (2 * W + 1), s ^ (m + 1) * oo p θ z 0 ≤ η * F := by
      have h4 : (∑ m ∈ range (2 * W + 1), s ^ m) * (1 - s) = 1 - s ^ (2 * W + 1) := geom_sum_mul_neg _ _
      have h5 : mQ ≤ F := by
        refine (hooQ W (by omega) (by omega)).trans ?_
        exact single_le_sum (f := fun i => oo p θ z (i + 1)) (fun i _ => hoo _)
          (mem_range.2 (by omega : W < P))
      have h6 : 0 ≤ ∑ m ∈ range (2 * W + 1), s ^ m := sum_nonneg fun _ _ => by positivity
      calc _ = s * ((∑ m ∈ range (2 * W + 1), s ^ m) * oo p θ z 0) := by
            rw [sum_mul, mul_sum]; exact sum_congr rfl fun m _ => by rw [pow_succ]; ring
        _ ≤ 1 * ((∑ m ∈ range (2 * W + 1), s ^ m) * (η * mQ * (1 - s))) :=
            mul_le_mul hs1.le (mul_le_mul_of_nonneg_left hoo0 h6) (mul_nonneg h6 (hoo 0)) zero_le_one
        _ = η * mQ * ((∑ m ∈ range (2 * W + 1), s ^ m) * (1 - s)) := by ring
        _ ≤ η * mQ * 1 := by
            rw [h4]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [pow_nonneg hs0.le (2 * W + 1)]
        _ ≤ _ := by rw [mul_one]; gcongr
    have h7 : (∑ k ∈ range (2 * W + 1), ff p θ z P k) * Sy ≤ F * Sy :=
      mul_le_mul_of_nonneg_right (ff_sum_le hθ hz _) (sum_nonneg fun m _ => hy0 m)
    rw [h2] at h1
    refine le_of_mul_le_mul_left ?_ hF0
    calc F * (1 - η) = F - η * F := by ring
      _ ≤ _ := by linarith
  have hB2W : ∀ b : ℕ, B₀ * (2 * L) * θ ^ W ≤ θ ^ b → B₀ * (2 * L) ≤ Xg θ z b := by
    intro b hb; rw [hXdiv, le_div_iff₀ (by positivity)]; exact hb
  refine ⟨W, z, max 1 Sy, by omega, hz, hzW, le_max_left _ _, le_max_right _ _, ?_⟩
  intro a b haQ hbQ ha hb
  have hb' := hB2W b hb
  have ha' : B₀ * Xg θ z a ≤ 1 := by
    rw [hXdiv, mul_div_assoc', div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_right hBB (by positivity)).trans ha
  have hbP : b ≤ P := by omega
  have hθmono : ∀ {m n : ℕ}, θ ^ m < θ ^ n → m < n := fun h => (pow_lt_pow_iff_right₀ hθ).1 h
  have hWb : W + K ≤ b := by
    have : θ ^ (W + K) ≤ θ ^ b := by
      rw [pow_add]
      calc _ ≤ θ ^ W * (2 * L) := by gcongr
        _ ≤ θ ^ W * (B₀ * (2 * L)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hB01) (by positivity)
        _ = B₀ * (2 * L) * θ ^ W := by ring
        _ ≤ _ := hb
    exact (pow_le_pow_iff_right₀ hθ).1 this
  have hLt : 1 < θ ^ K₂ := by linarith
  have haW : a < W := by
    refine hθmono (lt_of_lt_of_le ?_ ha)
    have : 0 < θ ^ a := by positivity
    have : 2 ≤ B₀ * (2 * L) := by nlinarith
    nlinarith
  -- upper bound for the mass
  have hSup : Sy ≤ 1 + 3 * η := by
    have h1 := partial_mul_le (ff_nonneg (p := p) (P := P) hθ hz) hy0 K (2 * W)
    have h2 : ∑ n ∈ range (K + 2 * W + 1), ∑ k ∈ range (n + 1), ff p θ z P k * yy p θ z P (n - k)
        ≤ F + η * F := by
      calc _ ≤ ∑ n ∈ range (K + 2 * W + 1), oo p θ z (n + 1) := by
            refine sum_le_sum fun n _ => ?_
            rw [hconv]
            have : 0 ≤ s ^ (n + 1) * oo p θ z 0 := mul_nonneg (by positivity) (hoo 0)
            linarith
        _ = F + ∑ n ∈ Ico P (K + 2 * W + 1), oo p θ z (n + 1) := by
            rw [hF, FF, sum_range_add_sum_Ico _ (by omega)]
        _ ≤ _ := by
            refine add_le_add le_rfl (T2 _ _ (by omega) (hBB.trans (hb'.trans ?_)))
            unfold Xg; gcongr; exact hθ.le
    have h3 := le_ff_sum (p := p) (P := P) hθ hz (K + 1)
    have h4 : (1 - η) * F * Sy ≤ F * (1 + η) := by
      calc _ ≤ (∑ k ∈ range (K + 1), ff p θ z P k) * Sy := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ h3) (sum_nonneg fun m _ => hy0 m)
            gcongr
        _ ≤ _ := h1.trans (h2.trans (le_of_eq (by ring)))
    have h5 : (1 - η) * Sy ≤ 1 + η := le_of_mul_le_mul_left (by linarith) hF0
    nlinarith
  set D := max 1 Sy with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDS : Sy ≤ D := le_max_right _ _
  have hD2 : D ≤ 1 + 3 * η := max_le (by linarith) hSup
  have hD0 : 0 < D := by linarith
  have hτη : τ = 40 * η := by rw [hη]; ring
  have hD3 : (1 - τ) * D ≤ 1 - 37 * η := by
    calc _ ≤ (1 - τ) * (1 + 3 * η) := mul_le_mul_of_nonneg_left hD2 (by linarith)
      _ ≤ _ := by rw [hτη]; nlinarith
  have hkap0 : ∀ i j, 0 ≤ kap p θ z P i j := fun i j => sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (Mk_nonneg hu0.le hu1.le (Xg_pos hθ hz i).le k) (Hq_pos _).le) (hy0 _)
  have hN0 : ∀ i, 0 ≤ Xg θ z i ^ (-p) := fun i => Real.rpow_nonneg (Xg_pos hθ hz i).le _
  have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ range P, f i
      = ∑ i ∈ range a, f i + ∑ i ∈ Ico a b, f i + ∑ i ∈ Ico b P, f i := fun f => by
    rw [sum_range_add_sum_Ico _ (by omega : a ≤ b), sum_range_add_sum_Ico _ hbP]
  have tl := T3 a ha'
  have th := T2 b P hbP (hBB.trans hb')
  have hFA : F / 2 ≤ ∑ i ∈ Ico a b, oo p θ z (i + 1) := by
    have := hsplit fun i => oo p θ z (i + 1)
    have h2 : ∑ i ∈ range P, oo p θ z (i + 1) = F := rfl
    rw [h2] at this
    nlinarith
  constructor
  · -- row1
    intro i _
    rw [← Finset.sum_div, div_le_iff₀ hD0]
    have hH := Hq_pos (Xg θ z i)
    have hM := Mk_nonneg hu0.le hu1.le (Xg_pos hθ hz i).le (u := θ⁻¹)
    have h1 := le_partial_mul (a := fun k => Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i))
      (fun k => div_nonneg (hM k) hH.le) hy0 (2 * W)
    have h2 : ∑ k ∈ range (2 * W + 1), Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i) ≤ rq (Xg θ z i) := by
      rw [← Finset.sum_div, div_le_iff₀ hH, mul_comm (rq _)]
      exact Mk_sum_le hu0.le (Xg_pos hθ hz i).le _
    calc _ ≤ ∑ j ∈ range P, kap p θ z P i j :=
          sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (by have := (mem_Ico.1 hj).2; omega))
            fun j _ _ => hkap0 i j
      _ ≤ _ := h1
      _ ≤ rq (Xg θ z i) * D := mul_le_mul h2 hDS (sum_nonneg fun m _ => hy0 m)
          (rq_nonneg (Xg_pos hθ hz i).le)
  · -- row2
    intro i _
    rw [← Finset.sum_div, le_div_iff₀ hD0]
    have hH := Hq_pos (Xg θ z i)
    have hM := Mk_nonneg hu0.le hu1.le (Xg_pos hθ hz i).le (u := θ⁻¹)
    have hr := rq_nonneg (Xg_pos hθ hz i).le
    have h1 := partial_mul_Ico (x := fun k => Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i))
      (fun k => div_nonneg (hM k) hH.le) hy0 (K := K) (a := a) (b := b) (by omega)
    have h2 : (1 - η) * rq (Xg θ z i)
        ≤ ∑ k ∈ range (K + 1), Mk θ⁻¹ (Xg θ z i) k / Hq (Xg θ z i) := by
      rw [← Finset.sum_div, le_div_iff₀ hH]
      refine le_trans ?_ (le_Mk_sum hu0.le hu1.le (Xg_pos hθ hz i).le (K + 1))
      have := mul_nonneg hH.le hr
      nlinarith
    have h3 : 1 - 19 * η ≤ ∑ m ∈ Ico a (b - K), yy p θ z P m := by
      have e : Sy = ∑ m ∈ range a, yy p θ z P m + ∑ m ∈ Ico a (b - K), yy p θ z P m
          + ∑ m ∈ Ico (b - K) P, yy p θ z P m := by
        rw [sum_range_add_sum_Ico _ (by omega : a ≤ b - K), sum_range_add_sum_Ico _ (by omega)]
      have cy : ∀ A : Finset ℕ, ∑ m ∈ A, oo p θ z (m + 1) ≤ η * F → ∑ m ∈ A, yy p θ z P m ≤ 9 * η := by
        intro A hA
        refine le_of_mul_le_mul_right ?_ hF0
        rw [sum_mul]
        calc _ ≤ ∑ m ∈ A, 9 * oo p θ z (m + 1) := sum_le_sum fun m _ => hyF m
          _ = 9 * ∑ m ∈ A, oo p θ z (m + 1) := by rw [mul_sum]
          _ ≤ _ := by linarith
      have c1 := cy _ tl
      have c2 := cy _ (T2 (b - K) P (by omega) (by
        have h4 : Xg θ z (b - K) * θ ^ K = Xg θ z b := by rw [hXr]; congr 1; omega
        have h5 := Xg_pos hθ hz (b - K)
        have h6 : B₀ * (2 * L) ≤ Xg θ z (b - K) * (2 * L) := by
          calc _ ≤ _ := hb'
            _ = _ := h4.symm
            _ ≤ _ := by gcongr
        exact le_of_mul_le_mul_right h6 (by linarith)))
      linarith
    calc (1 - τ) * rq (Xg θ z i) * D = (1 - τ) * D * rq (Xg θ z i) := by ring
      _ ≤ (1 - 37 * η) * rq (Xg θ z i) := by gcongr
      _ ≤ ((1 - η) * rq (Xg θ z i)) * (1 - 19 * η) := by nlinarith [mul_nonneg hr (sq_nonneg η), mul_nonneg hr hη0.le]
      _ ≤ _ := mul_le_mul h2 h3 (by linarith) (sum_nonneg fun k _ => div_nonneg (hM k) hH.le)
      _ ≤ _ := h1
  · -- col1
    intro j _
    have h1 := kap_inv (p := p) hθ hz hP j
    have h2 : ∑ i ∈ Ico a b, Xg θ z i ^ (-p) * kap p θ z P i j ≤ oo p θ z (j + 1) := by
      calc _ ≤ ∑ i ∈ range P, Xg θ z i ^ (-p) * kap p θ z P i j :=
            sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (by have := (mem_Ico.1 hj).2; omega))
              fun i _ _ => mul_nonneg (hN0 i) (hkap0 i j)
        _ ≤ _ := by
            rw [h1]
            have : 0 ≤ (θ⁻¹ ^ 3) ^ (j + 1) * oo p θ z 0 := mul_nonneg (by positivity) (hoo 0)
            linarith
    simp only [mul_div_assoc']
    rw [← Finset.sum_div, div_le_iff₀ hD0, ← oo_succ]
    nlinarith [hoo (j + 1)]
  · -- col2
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have h1 := kap_inv (p := p) hθ hz hP j
    rw [hsplit] at h1
    have out : ∀ A : Finset ℕ, ∑ m ∈ A, oo p θ z (m + 1) ≤ η * F →
        ∑ i ∈ A, Xg θ z i ^ (-p) * kap p θ z P i j ≤ 18 * η * oo p θ z (j + 1) := by
      intro A hA
      refine le_of_mul_le_mul_right ?_ hF0
      rw [sum_mul]
      calc _ ≤ ∑ i ∈ A, oo p θ z (i + 1) * (18 * oo p θ z (j + 1)) := by
            refine sum_le_sum fun i _ => ?_
            have := mul_le_mul_of_nonneg_left (kap_le (p := p) hp hp1 hθ hz hP i j) (hN0 i)
            rw [oo_succ i]; linarith
        _ = (∑ i ∈ A, oo p θ z (i + 1)) * (18 * oo p θ z (j + 1)) := by rw [sum_mul]
        _ ≤ η * F * (18 * oo p θ z (j + 1)) := by
            have := hoo (j + 1); gcongr
        _ = _ := by ring
    have o1 := out _ tl
    have o2 := out _ th
    have o3 := hbd j (by omega) (by omega)
    simp only [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ hD0, ← oo_succ]
    calc _ = (1 - τ) * D * oo p θ z (j + 1) := by ring
      _ ≤ (1 - 37 * η) * oo p θ z (j + 1) := mul_le_mul_of_nonneg_right hD3 (hoo _)
      _ ≤ _ := by
        change _ = _ - s ^ (j + 1) * oo p θ z 0 at h1
        linarith
  · -- low
    intro i _ j hj
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have h1 := le_kap (p := p) hp hp1 hθ hz hP i hK2 (by linarith) (by omega : 2 * K₂ ≤ j)
    have h2 := hkap0 i j
    simp only [← oo_succ]
    rw [div_mul_eq_mul_div (kap p θ z P i j), le_div_iff₀ hD0]
    have h3 : 0 ≤ rq (Xg θ z i) * oo p θ z (j + 1) :=
      mul_nonneg (rq_nonneg (Xg_pos hθ hz i).le) (hoo _)
    calc _ ≤ 1 / 4 ^ 16 * (4 ^ 14 * (kap p θ z P i j * F)) * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith) hD0.le ?_
          have := mul_nonneg h2 hF0.le
          positivity
      _ ≤ kap p θ z P i j * (F / 2) := by have := mul_nonneg h2 hF0.le; nlinarith
      _ ≤ _ := by gcongr
  · -- cost
    have hl0 : 0 < Real.log θ := Real.log_pos hθ
    have hl1 : Real.log θ ≤ 1 := by have := Real.log_le_sub_one_of_pos h0; linarith
    have h1 : Real.log θ * p / 2 ≤ δ := by
      have e : θ ^ (-p) = Real.exp (-(Real.log θ * p)) := by
        rw [Real.rpow_def_of_pos h0]; congr 1; ring
      have h2 : Real.exp (-(Real.log θ * p)) ≤ 1 / (1 + Real.log θ * p) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (Real.log θ * p)])
      have hy : 0 < Real.log θ * p := by positivity
      have hy1 : Real.log θ * p ≤ 1 := by nlinarith
      have h3 : 1 / (1 + Real.log θ * p) ≤ 1 - Real.log θ * p / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [hδ, e]; linarith
    have h2 : δ * F ≤ 2 := by
      have a1 := tail_low (p := p) hp1 hθ hz hXW.le
      have a2 := tail_high (p := p) hθ hz (by omega : W ≤ P)
      rw [hXW] at a1 a2
      rw [Real.one_rpow] at a2
      have a3 : F = ∑ m ∈ range W, oo p θ z (m + 1) + ∑ m ∈ Ico W P, oo p θ z (m + 1) := by
        rw [hF, FF, sum_range_add_sum_Ico _ (by omega)]
      have a4 : 0 ≤ ∑ m ∈ range W, oo p θ z (m + 1) := sum_nonneg fun m _ => hoo _
      have a5 := mul_le_mul_of_nonneg_right hδθ a4
      rw [a3, mul_add]; linarith
    have h3 : ∑ i ∈ Ico a b, Xg θ z i ^ (-p) * rq (Xg θ z i) ≤ F :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (by have := (mem_Ico.1 hj).2; omega))
        fun i _ _ => hoo (i + 1)
    rw [le_div_iff₀ hp]
    have h4 := mul_le_mul_of_nonneg_right h1 hF0.le
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hl0 hp).le]

end Lower
#print axioms Lower.restart_window
