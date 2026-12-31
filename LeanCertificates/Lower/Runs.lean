import LeanCertificates.Lower.Chain

/-!
# Finding a scale and a run of cheap gaps in an arbitrary schedule
-/

open Finset

namespace Lower

/-- Number of entries at least `H`. -/
noncomputable def cnt (H : ℝ) (h : List ℝ) : ℕ := (h.filter fun t => decide (H ≤ t)).length

theorem cnt_cons (H t : ℝ) (h : List ℝ) :
    (cnt H (t :: h) : ℝ) = (if H ≤ t then 1 else 0) + cnt H h := by
  unfold cnt
  by_cases ht : H ≤ t <;> simp [ht, add_comm]

theorem cnt_le (H : ℝ) (h : List ℝ) : cnt H h ≤ h.length := List.length_filter_le _ _

theorem sum_cnt (h : List ℝ) (n : ℕ) (w : ℕ → ℝ) (H : ℕ → ℝ) :
    (h.map fun t => ∑ i ∈ range n, w i * if H i ≤ t then 1 else 0).sum
      = ∑ i ∈ range n, w i * cnt (H i) h := by
  induction h with
  | nil => simp [cnt]
  | cons t h ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib, cnt_cons, mul_add]

/-- Dyadic bins: any weight `θ^i` at the bin index dominates `t^β`, `θ = 2^β`. -/
theorem bin_le {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : t < 2 ^ n) :
    t ^ β ≤ 1 + ∑ i ∈ range n, ((2 : ℝ) ^ β) ^ (i + 1) * if (2 : ℝ) ^ i ≤ t then 1 else 0 := by
  have hs : ∀ i ∈ range n, 0 ≤ ((2 : ℝ) ^ β) ^ (i + 1) * if (2 : ℝ) ^ i ≤ t then (1 : ℝ) else 0 := by
    intro i _; split_ifs <;> positivity
  by_cases h1 : t < 1
  · have := Real.rpow_le_one ht h1.le hβ
    linarith [Finset.sum_nonneg hs]
  push Not at h1
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  have hin : i < n := by
    by_contra h; push Not at h
    exact absurd (hi1.trans_lt hn) (not_lt.2 (pow_le_pow_right₀ (by norm_num) h))
  have h2 : t ^ β ≤ ((2 : ℝ) ^ β) ^ (i + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    exact Real.rpow_le_rpow ht hi2.le hβ
  have h3 := Finset.single_le_sum hs (mem_range.2 hin)
  simp only [hi1, ite_true, mul_one] at h3
  linarith

/-! ### Blocks: a mark followed by a gap -/

abbrev Blocks := List (ℝ × List ℝ)

def flat (bs : Blocks) : List ℝ := bs.flatMap fun b => b.1 :: b.2

theorem flat_cons (b : ℝ × List ℝ) (bs) : flat (b :: bs) = b.1 :: (b.2 ++ flat bs) := by
  simp [flat]

theorem exists_blocks (H : ℝ) (h : List ℝ) : ∃ (pre : List ℝ) (bs : Blocks), h = pre ++ flat bs ∧
    (∀ t ∈ pre, t < H) ∧ (∀ b ∈ bs, H ≤ b.1 ∧ ∀ t ∈ b.2, t < H) ∧ bs.length = cnt H h := by
  induction h with
  | nil => exact ⟨[], [], by simp [flat], by simp, by simp, by simp [cnt]⟩
  | cons t h ih =>
    obtain ⟨pre, bs, h1, h2, h3, h4⟩ := ih
    by_cases ht : H ≤ t
    · refine ⟨[], (t, pre) :: bs, by simp [flat_cons, h1], by simp, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨ht, h2⟩
        · exact h3 b hb
      · simp only [List.length_cons, h4, cnt, List.filter_cons, ht, decide_true, ite_true]
    · refine ⟨t :: pre, bs, by simp [h1], ?_, h3, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact not_le.1 ht
        · exact h2 s hs
      · simp only [h4, cnt, List.filter_cons, ht, decide_false]; simp

/-- Among `n ≥ m + 1` nonnegative costs some window of `m` consecutive ones is cheap. -/
theorem window {m : ℕ} (hm : 0 < m) {D : ℝ} (_ : 0 ≤ D) (n : ℕ) (c : List ℝ) (hc : c.length = n)
    (h0 : ∀ t ∈ c, 0 ≤ t) (h : ∀ i, i + m + 1 ≤ n → D ≤ ((c.drop i).take m).sum) :
    D * ((n - 1) / m : ℕ) ≤ c.sum := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hn : m ≤ n - 1
    · have h1 := ih (n - m) (by omega) (c.drop m) (by simp [hc])
        (fun t ht => h0 t (List.mem_of_mem_drop ht)) (fun i hi => by
          have := h (m + i) (by omega)
          rwa [List.drop_drop])
      have h2 := h 0 (by omega)
      rw [List.drop_zero] at h2
      have e : (n - 1) / m = (n - m - 1) / m + 1 := by
        rw [show n - 1 = n - m - 1 + m by omega, Nat.add_div_right _ hm]
      rw [e]; push_cast
      rw [← List.sum_take_add_sum_drop c m]
      linarith
    · rw [Nat.div_eq_of_lt (by omega)]
      simpa using List.sum_nonneg h0

theorem exists_window {m n : ℕ} (hm : 0 < m) (hn : m + 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) (c : List ℝ)
    (hc : c.length = n) (h0 : ∀ t ∈ c, 0 ≤ t) (hs : c.sum ≤ C * n) :
    ∃ i, i + m + 1 ≤ n ∧ ((c.drop i).take m).sum ≤ (4 * C + 1) * m := by
  by_contra h
  push Not at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := window hm (D := (4 * C + 1) * m) (by positivity) n c hc h0 fun i hi => (h i hi).le
  have h2 : (n : ℝ) ≤ 4 * (m * ((n - 1) / m : ℕ)) := by
    have h3 : n - 1 < m * ((n - 1) / m) + m := Nat.lt_mul_div_succ _ hm
    have h4 : 1 ≤ (n - 1) / m := (Nat.one_le_div_iff hm).2 (by omega)
    have h5 : m ≤ m * ((n - 1) / m) := Nat.le_mul_of_pos_right _ h4
    have : n ≤ 4 * (m * ((n - 1) / m)) := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith

/-! ### From a window of blocks to the choices of a chain -/

noncomputable def cost (β H : ℝ) (g : List ℝ) : ℝ := (g.map fun t => (t / H) ^ β).sum

noncomputable def choice (β H : ℝ) (g : List ℝ) : ℕ × ℕ :=
  (⌊cost β H g⌋₊ + 1, ⌊2 * (g.sum / H)⌋₊ + 1)

theorem cost_nonneg {β H : ℝ} (hH : 0 < H) {g : List ℝ} (h : ∀ t ∈ g, 0 ≤ t) : 0 ≤ cost β H g :=
  List.sum_nonneg fun y hy => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact Real.rpow_nonneg (div_nonneg (h t ht) hH.le) β

theorem sum_le_cost {β H : ℝ} (hH : 0 < H) (hβ1 : β ≤ 1) {g : List ℝ}
    (h : ∀ t ∈ g, 0 ≤ t ∧ t < H) : g.sum / H ≤ cost β H g := by
  have := sum_div g (fun t => t) H
  rw [List.map_id'] at this
  rw [← this]
  exact List.sum_le_sum fun t ht => Real.self_le_rpow_of_le_one (div_nonneg (h t ht).1 hH.le)
    ((div_le_one hH).2 (h t ht).2.le) hβ1

/-- A chain needs its last gap closed by a mark, so `m+1` blocks give `m` links. -/
theorem match_blocks {β H : ℝ} (hH : 0 < H) (bs : Blocks) (b : ℝ × List ℝ) (tail : List ℝ)
    (hb : ∀ a ∈ b :: bs, H ≤ a.1 ∧ ∀ t ∈ a.2, 0 ≤ t) :
    Match β H (((b :: bs).dropLast).map fun a => choice β H a.2) (b.2 ++ (flat bs ++ tail)) := by
  induction bs generalizing b with
  | nil => trivial
  | cons a bs ih =>
    have hg := (hb b (by simp)).2
    have h2 : 0 ≤ 2 * (b.2.sum / H) :=
      mul_nonneg (by norm_num) (div_nonneg (List.sum_nonneg hg) hH.le)
    simp only [List.dropLast_cons_cons, List.map_cons]
    refine ⟨b.2, a.1, a.2 ++ (flat bs ++ tail), by simp [flat_cons], (hb a (by simp)).1, ?_, ?_, ?_,
      ih a fun d hd => hb d (by simp only [List.mem_cons] at hd ⊢; tauto)⟩
    · simp only [choice]; push_cast; exact (Nat.lt_floor_add_one _).le
    · simp only [choice]; push_cast; exact (Nat.lt_floor_add_one _).le
    · simp only [choice]; push_cast; linarith [Nat.floor_le h2]

theorem choice_sum {β H : ℝ} (hH : 0 < H) (hβ1 : β ≤ 1) (bs : Blocks)
    (hb : ∀ a ∈ bs, ∀ t ∈ a.2, 0 ≤ t ∧ t < H) :
    (((bs.map fun a => choice β H a.2).map fun c => c.1 + c.2).sum : ℕ)
      ≤ 3 * (bs.map fun a => cost β H a.2).sum + 2 * (bs.length : ℝ) := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    have := ih fun d hd => hb d (by simp [hd])
    have ha := hb a (by simp)
    have h1 := cost_nonneg (β := β) hH fun t ht => (ha t ht).1
    have h2 := sum_le_cost hH hβ1 ha
    have h3 : 0 ≤ 2 * (a.2.sum / H) :=
      mul_nonneg (by norm_num) (div_nonneg (List.sum_nonneg fun t ht => (ha t ht).1) hH.le)
    have h4 := Nat.floor_le h1
    have h5 := Nat.floor_le h3
    simp only [List.map_cons, List.sum_cons, List.length_cons, choice] at this ⊢
    push_cast at this ⊢
    linarith

/-- Costs of all gaps are bounded by the cost of all small entries. -/
theorem cost_blocks {β H : ℝ} (hH : 0 < H) (pre : List ℝ) (bs : Blocks)
    (h0 : ∀ t ∈ pre ++ flat bs, 0 ≤ t) (hb : ∀ b ∈ bs, H ≤ b.1 ∧ ∀ t ∈ b.2, t < H) :
    (bs.map fun a => cost β H a.2).sum
      ≤ ((pre ++ flat bs).map fun t => if t < H then (t / H) ^ β else 0).sum := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ if t < H then (t / H) ^ β else 0 := by
    intro t ht; split_ifs
    · exact Real.rpow_nonneg (div_nonneg ht hH.le) β
    · exact le_rfl
  rw [List.map_append, List.sum_append]
  have h1 : 0 ≤ (pre.map fun t => if t < H then (t / H) ^ β else 0).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy; exact hnn t (h0 t (by simp [ht]))
  refine le_trans ?_ (le_add_of_nonneg_left h1)
  clear h0 h1
  induction bs with
  | nil => simp [flat]
  | cons a bs ih =>
    have ha := hb a (by simp)
    simp only [List.map_cons, List.sum_cons, flat_cons, List.map_append, List.sum_append,
      not_lt.2 ha.1, ite_false, zero_add]
    refine add_le_add (le_of_eq (congrArg List.sum (List.map_congr_left fun t ht => ?_)))
      (ih fun b hb' => hb b (by simp [hb']))
    rw [ite_eq_left (ha.2 t ht)]

theorem pow_root {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (2 : ℝ) ^ k = (((2 : ℝ) ^ b) ^ k) ^ (1 / b) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ b := Real.rpow_nonneg h2 b
  rw [← Real.rpow_natCast ((2 : ℝ) ^ b), ← Real.rpow_mul h3, ← Real.rpow_mul h2,
    ← Real.rpow_natCast]
  congr 1; field_simp

/-! ### The best scale -/

/-- A scale `2^k` with many marks and cheap small steps. The two assumptions come from the quadratic
tests. `G` is the maximal value of `2^(kb) n_k`. -/
theorem exists_scale {β b q' : ℝ} (hb0 : 0 < b) (hbβ : b < β) (hb1 : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T m R : ℕ) (h : List ℝ), h.length = T → (∀ t ∈ h, 0 ≤ t) →
      (∀ t ∈ h, t < 2 ^ R) → 0 < T → (2 * T : ℝ) ≤ (T : ℝ) ^ q' → C * T ≤ ((T : ℝ) ^ q') ^ b →
      (∀ k, cnt (2 ^ k) h ≤ m → (T : ℝ) ^ q' < (h.map fun t => if t < 2 ^ k then t else 0).sum) →
      ∃ k < R, m + 1 ≤ cnt (2 ^ k) h ∧ (T : ℝ) ^ q' ≤ C * (2 ^ k * (T : ℝ) ^ (1 / b)) ∧
        (h.map fun t => if t < 2 ^ k then (t / 2 ^ k) ^ β else 0).sum ≤ C * cnt (2 ^ k) h := by
  set ρ : ℝ := 2 ^ b with hρ
  set θ : ℝ := 2 ^ β with hθ
  have hρ1 : 1 < ρ := Real.one_lt_rpow (by norm_num) hb0
  have hρ2 : ρ < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hb1
    simpa using this
  have hρθ : ρ < θ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hbβ
  have hρ0 : 0 < ρ := by linarith
  have hθ0 : 0 < θ := by linarith
  -- constants
  set C1 : ℝ := 4 / (2 / ρ - 1) with hC1
  have hr1 : 0 < 2 / ρ - 1 := sub_pos.2 ((one_lt_div hρ0).2 hρ2)
  have hC10 : 0 < C1 := by positivity
  set C2 : ℝ := θ / (θ / ρ - 1) with hC2
  have hr2 : 0 < θ / ρ - 1 := sub_pos.2 ((one_lt_div hρ0).2 hρθ)
  have hC20 : 0 < C2 := by positivity
  set C3 : ℝ := (2 * C1) ^ b with hC3
  have hC30 : 0 < C3 := Real.rpow_pos_of_pos (by positivity) b
  refine ⟨2 * C1 + C3 + (1 + C2), by positivity, ?_⟩
  intro T m R h hlen h0 hR hT hT2 hTb hrem
  set N : ℕ → ℝ := fun k => cnt (2 ^ k) h with hN
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hTq : 0 < (T : ℝ) ^ q' := Real.rpow_pos_of_pos hTpos _
  -- the largest scale with more than `m` marks
  let P : ℕ → Prop := fun k => m + 1 ≤ cnt (2 ^ k) h
  have hsmall : ∀ k, (h.map fun t => if t < (2 : ℝ) ^ k then t else 0).sum
      ≤ T + ∑ i ∈ range k, (2 : ℝ) ^ (i + 1) * N i := by
    intro k
    have h1 : ∀ t ∈ h, (if t < (2 : ℝ) ^ k then t else 0)
        ≤ 1 + ∑ i ∈ range k, (2 : ℝ) ^ (i + 1) * if (2 : ℝ) ^ i ≤ t then 1 else 0 := by
      intro t ht
      split_ifs with h2
      · have := bin_le (β := 1) zero_le_one (h0 t ht) h2
        simpa using this
      · have : 0 ≤ ∑ i ∈ range k, (2 : ℝ) ^ (i + 1) * if (2 : ℝ) ^ i ≤ t then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        linarith
    refine (List.sum_le_sum h1).trans (le_of_eq ?_)
    rw [List.sum_map_add, sum_cnt]
    simp [hlen, hN]
  have hP0 : P 0 := by
    by_contra hP
    have h1 := hrem 0 (by simp only [P] at hP; omega)
    have h2 := hsmall 0
    simp only [range_zero, Finset.sum_empty, add_zero] at h2
    linarith
  have hPR : ∀ k, P k → k < R := by
    intro k hk
    by_contra hkR; push Not at hkR
    have : cnt (2 ^ k) h = 0 := by
      simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_le]
      exact fun t ht => (hR t ht).trans_le (pow_le_pow_right₀ (by norm_num) hkR)
    simp only [P, this] at hk; omega
  classical
  let S := (range R).filter P
  have hS : S.Nonempty := ⟨0, by simp [S, hP0, hPR 0 hP0]⟩
  -- largest admissible scale and best scale
  obtain ⟨ks, hks, hksm⟩ := S.exists_max_image id hS
  obtain ⟨k, hk, hkm⟩ := S.exists_max_image (fun k => ρ ^ k * N k) hS
  have hkP : P k := (mem_filter.1 hk).2
  have hksP : P ks := (mem_filter.1 hks).2
  have hPS : ∀ i, P i → i ∈ S := fun i hi => mem_filter.2 ⟨mem_range.2 (hPR i hi), hi⟩
  have hanti : ∀ i j, i ≤ j → cnt (2 ^ j) h ≤ cnt (2 ^ i) h := by
    intro i j hij
    unfold cnt
    refine List.Sublist.length_le (List.monotone_filter_right h fun t ht => ?_)
    simp only [decide_eq_true_eq] at ht ⊢
    exact (pow_le_pow_right₀ (by norm_num) hij).trans ht
  set G := ρ ^ k * N k with hG
  have hNG : ∀ i ≤ ks, N i ≤ G / ρ ^ i := fun i hi => by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hkm i (hPS i (le_trans hksP (hanti i ks hi)))
  have hkks : k ≤ ks := hksm k hk
  have hGpos : 0 < G := by
    have : (0 : ℝ) < N k := by
      simp only [hN]; exact_mod_cast (by simp only [P] at hkP; omega : 0 < cnt (2 ^ k) h)
    positivity
  -- lower bound for `G`
  have hkey : (T : ℝ) ^ q' ≤ 2 * C1 * G ^ (1 / b) := by
    have h1 := hrem (ks + 1) (by
      by_contra hc
      have : ks + 1 ∈ S := hPS _ (by simp only [P]; omega)
      have := hksm _ this
      simp only [id] at this; omega)
    have h2 := hsmall (ks + 1)
    have h3 : ∑ i ∈ range (ks + 1), (2 : ℝ) ^ (i + 1) * N i ≤ C1 * (G * (2 / ρ) ^ ks) := by
      calc _ ≤ ∑ i ∈ range (ks + 1), 2 * G * (2 / ρ) ^ i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have := mul_le_mul_of_nonneg_left (hNG i (by have := mem_range.1 hi; omega))
              (by positivity : (0 : ℝ) ≤ 2 ^ (i + 1))
            refine this.trans (le_of_eq ?_)
            rw [div_pow, pow_succ]; field_simp
        _ = 2 * G * (((2 / ρ) ^ (ks + 1) - 1) / (2 / ρ - 1)) := by
            rw [← Finset.mul_sum, geom_sum_eq (by linarith)]
        _ ≤ 2 * G * ((2 * (2 / ρ) ^ ks) / (2 / ρ - 1)) := by
            gcongr
            rw [pow_succ]
            have : 2 / ρ ≤ 2 := by rw [div_le_iff₀ hρ0]; linarith
            nlinarith [pow_pos (by positivity : 0 < 2 / ρ) ks]
        _ = _ := by rw [hC1]; ring
    have h4 : ρ ^ ks ≤ G := by
      have h5 := hkm ks hks
      have h6 : (1 : ℝ) ≤ N ks := by
        simp only [hN]; exact_mod_cast (by simp only [P] at hksP; omega : 1 ≤ cnt (2 ^ ks) h)
      calc ρ ^ ks ≤ ρ ^ ks * N ks := le_mul_of_one_le_right (by positivity) h6
        _ ≤ G := h5
    have h7 : G * (2 / ρ) ^ ks ≤ G ^ (1 / b) := by
      have e1 : (2 : ℝ) ^ ks = (ρ ^ ks) ^ (1 / b) := pow_root hb0 _
      have e2 : (2 / ρ) ^ ks = (ρ ^ ks) ^ (1 / b - 1) := by
        rw [div_pow, e1, Real.rpow_sub (by positivity), Real.rpow_one]
      have h8 : 0 ≤ 1 / b - 1 := by rw [sub_nonneg, le_div_iff₀ hb0]; linarith
      calc G * (2 / ρ) ^ ks ≤ G * G ^ (1 / b - 1) := by
            rw [e2]; gcongr
        _ = _ := by rw [Real.rpow_sub hGpos, Real.rpow_one]; field_simp
    have h9 := mul_le_mul_of_nonneg_left h7 hC10.le
    linarith
  have hNT : N k ≤ T := by
    simp only [hN]; exact_mod_cast hlen ▸ cnt_le _ h
  have hTG : (T : ℝ) ≤ G := by
    have h1 := Real.rpow_le_rpow hTq.le hkey hb0.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hGpos.le,
      one_div_mul_cancel hb0.ne', Real.rpow_one] at h1
    have h2 : C3 * T ≤ C3 * G := le_trans (by
      refine le_trans ?_ hTb
      have : 0 < 2 * C1 + (1 + C2) := by positivity
      nlinarith) h1
    exact le_of_mul_le_mul_left h2 hC30
  refine ⟨k, hPR k hkP, hkP, ?_, ?_⟩
  · have h1 : G ^ (1 / b) ≤ 2 ^ k * (T : ℝ) ^ (1 / b) := by
      have e1 : (2 : ℝ) ^ k = (ρ ^ k) ^ (1 / b) := pow_root hb0 _
      rw [e1, ← Real.mul_rpow (by positivity) hTpos.le]
      exact Real.rpow_le_rpow hGpos.le (mul_le_mul_of_nonneg_left hNT (by positivity))
        (by positivity)
    refine hkey.trans (mul_le_mul (by linarith) h1 (by positivity) (by positivity))
  · -- cost of the small entries
    have hterm : ∀ t ∈ h, (if t < (2 : ℝ) ^ k then (t / 2 ^ k) ^ β else 0)
        ≤ (θ ^ k)⁻¹ * (1 + ∑ i ∈ range k, θ ^ (i + 1) * if (2 : ℝ) ^ i ≤ t then 1 else 0) := by
      intro t ht
      split_ifs with h2
      · have h3 := bin_le (β := β) (by linarith) (h0 t ht) h2
        rw [Real.div_rpow (h0 t ht) (by positivity)]
        have e : ((2 : ℝ) ^ k) ^ β = θ ^ k := by
          rw [hθ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [e, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      · have : 0 ≤ ∑ i ∈ range k, θ ^ (i + 1) * if (2 : ℝ) ^ i ≤ t then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        positivity
    have h1 : (h.map fun t => if t < (2 : ℝ) ^ k then (t / 2 ^ k) ^ β else 0).sum
        ≤ (θ ^ k)⁻¹ * (T + ∑ i ∈ range k, θ ^ (i + 1) * N i) := by
      refine (List.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [List.sum_map_mul_left, List.sum_map_add, sum_cnt]
      simp [hlen, hN]
    have h2 : ∑ i ∈ range k, θ ^ (i + 1) * N i ≤ C2 * θ ^ k * N k := by
      calc _ ≤ ∑ i ∈ range k, θ * G * (θ / ρ) ^ i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have := mul_le_mul_of_nonneg_left (hNG i (by have := mem_range.1 hi; omega))
              (by positivity : 0 ≤ θ ^ (i + 1))
            refine this.trans (le_of_eq ?_)
            rw [div_pow, pow_succ]; field_simp
        _ = θ * G * (((θ / ρ) ^ k - 1) / (θ / ρ - 1)) := by
            rw [← Finset.mul_sum, geom_sum_eq (by linarith)]
        _ ≤ θ * G * ((θ / ρ) ^ k / (θ / ρ - 1)) := by gcongr; linarith
        _ = _ := by rw [hC2, hG, div_pow]; field_simp
    have h3 : (T : ℝ) ≤ θ ^ k * N k := by
      refine hTG.trans ?_
      have : ρ ^ k ≤ θ ^ k := pow_le_pow_left₀ hρ0.le hρθ.le k
      exact mul_le_mul_of_nonneg_right this (by simp only [hN]; positivity)
    calc _ ≤ _ := h1
      _ ≤ (θ ^ k)⁻¹ * (θ ^ k * N k + C2 * θ ^ k * N k) := by gcongr
      _ = (1 + C2) * N k := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by simp only [hN]; positivity)

/-- A schedule that passes the quadratic tests follows some bounded list of choices. -/
theorem exists_run {β H C : ℝ} (hH : 0 < H) (hβ1 : β ≤ 1) (hC : 0 ≤ C) {m : ℕ} (hm : 0 < m)
    (h : List ℝ) (h0 : ∀ t ∈ h, 0 ≤ t) (hn : m + 1 ≤ cnt H h)
    (hc : (h.map fun t => if t < H then (t / H) ^ β else 0).sum ≤ C * cnt H h) :
    ∃ (cs : List (ℕ × ℕ)) (pre : List ℝ) (μ : ℝ) (rest : List ℝ), h = pre ++ μ :: rest ∧ H ≤ μ ∧
      cs.length = m ∧ (∀ c ∈ cs, 1 ≤ c.1 ∧ 1 ≤ c.2) ∧ Match β H cs rest ∧
      (((cs.map fun c => c.1 + c.2).sum : ℕ) : ℝ) ≤ (12 * C + 5) * m := by
  obtain ⟨pre, bs, rfl, h1, h2, h3⟩ := exists_blocks H h
  have h4 := (cost_blocks (β := β) hH pre bs h0 h2).trans hc
  rw [← h3] at h4 hn
  have hbs0 : ∀ a ∈ bs, ∀ t ∈ a.2, 0 ≤ t := fun a ha t ht => h0 t (by
    simp only [flat, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨a, ha, by simp [ht]⟩)
  obtain ⟨i, hi, hw⟩ := exists_window hm hn hC (bs.map fun a => cost β H a.2) (by simp)
    (fun t ht => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact cost_nonneg hH (hbs0 a ha)) h4
  -- the `m+1` blocks from `i`
  obtain ⟨b, ws, hbw⟩ : ∃ b ws, (bs.drop i).take (m + 1) = b :: ws := by
    cases hq : (bs.drop i).take (m + 1) with
    | nil =>
      have := congrArg List.length hq
      simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
    | cons b ws => exact ⟨b, ws, rfl⟩
  have hmem : ∀ a ∈ b :: ws, a ∈ bs := fun a ha => by
    rw [← hbw] at ha; exact List.mem_of_mem_drop (List.mem_of_mem_take ha)
  have hsplit : bs = bs.take i ++ ((b :: ws) ++ (bs.drop i).drop (m + 1)) := by
    rw [← hbw, List.take_append_drop, List.take_append_drop]
  have hdl : (b :: ws).dropLast = (bs.drop i).take m := by
    rw [← hbw, List.dropLast_take (by simp; omega)]; simp
  have hlen : ((b :: ws).dropLast).length = m := by rw [hdl]; simp; omega
  refine ⟨((b :: ws).dropLast).map fun a => choice β H a.2, pre ++ flat (bs.take i), b.1,
    b.2 ++ (flat ws ++ flat ((bs.drop i).drop (m + 1))), ?_, (h2 b (hmem b (by simp))).1,
    by rw [List.length_map, hlen], ?_, ?_, ?_⟩
  · conv_lhs => rw [hsplit]
    simp [flat]
  · intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
    simp [choice]
  · exact match_blocks hH ws b _ fun a ha => ⟨(h2 a (hmem a ha)).1, hbs0 a (hmem a ha)⟩
  · have h5 := choice_sum hH hβ1 ((b :: ws).dropLast) fun a ha t ht =>
      ⟨hbs0 a (hmem a (List.mem_of_mem_dropLast ha)) t ht,
        (h2 a (hmem a (List.mem_of_mem_dropLast ha))).2 t ht⟩
    have h6 : (((b :: ws).dropLast).map fun a => cost β H a.2).sum ≤ (4 * C + 1) * m := by
      rw [hdl, List.map_take, List.map_drop]; exact hw
    rw [hlen] at h5
    refine h5.trans ?_
    linarith

end Lower
