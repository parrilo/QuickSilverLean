import LeanCertificates.Lower.Local

/-!
# Scalar tests that enforce small steps after a large one (Appendix C2)

One test is `-x + L [x-b]_ρ + L [-x]_{2L}`, started at zero. If a large step jumps past `b`, then
the steep ramp makes any later step costly unless it is small compared to the time elapsed since.
-/

open scoped RealInnerProductSpace
open GD

namespace Lower

theorem ramp_mono {ρ : ℝ} (hρ : 0 < ρ) {s t : ℝ} (h : s ≤ t) : ramp ρ s ≤ ramp ρ t := by
  have := ramp_sub hρ s t
  nlinarith [mul_nonneg (ramp'_nonneg ρ s) (sub_nonneg.2 h)]

noncomputable def tq (L ρ b x : ℝ) : ℝ := -x + L * ramp ρ (x - b) + L * ramp (2 * L) (-x)
noncomputable def tq' (L ρ b x : ℝ) : ℝ := -1 + L * ramp' ρ (x - b) - L * ramp' (2 * L) (-x)

theorem cvx_tq {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (b : ℝ) :
    Cvx (tq L ρ b) (tq' L ρ b) (L * (1 / ρ) + L * (1 / (2 * L))) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (ramp_sub hρ (x - b) (y - b)) hL.le
    have h2 := mul_le_mul_of_nonneg_left (ramp_sub (by positivity : 0 < 2 * L) (-x) (-y)) hL.le
    rw [re_inner]; unfold tq tq'; linarith
  · have h1 := ramp'_lip hρ (x - b) (y - b)
    have h2 := ramp'_lip (by positivity : 0 < 2 * L) (-x) (-y)
    rw [show x - b - (y - b) = x - y by ring] at h1
    rw [show -x - -y = -(x - y) by ring, abs_neg] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have e : tq' L ρ b x - tq' L ρ b y = L * (ramp' ρ (x - b) - ramp' ρ (y - b))
        - L * (ramp' (2 * L) (-x) - ramp' (2 * L) (-y)) := by unfold tq'; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hL, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hL.le
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hL.le

theorem tq'_bdd {L ρ b : ℝ} (hL : 0 < L) (x : ℝ) : ‖tq' L ρ b x‖ ≤ 1 + 2 * L := by
  have a1 := ramp'_nonneg ρ (x - b)
  have a2 := ramp'_le ρ (x - b)
  have a3 := ramp'_nonneg (2 * L) (-x)
  have a4 := ramp'_le (2 * L) (-x)
  rw [Real.norm_eq_abs, abs_le]; unfold tq'
  constructor <;> nlinarith

section
variable {L ρ b : ℝ}

theorem tq_ge (hL : 0 < L) (hρ : 0 < ρ) (x : ℝ) : -x ≤ tq L ρ b x := by
  have h1 := mul_nonneg hL.le (ramp_nonneg hρ (x - b))
  have h2 := mul_nonneg hL.le (ramp_nonneg (by positivity : 0 < 2 * L) (-x))
  unfold tq; linarith

theorem step_up (hL : 0 < L) {t x : ℝ} (ht : 0 ≤ t) (_ : t ≤ 1) :
    x - t * tq' L ρ b x ≤ min x 0 * (1 - t / 2) + max x 0 + t := by
  have a1 := mul_nonneg ht (mul_nonneg hL.le (ramp'_nonneg ρ (x - b)))
  rcases le_total 0 x with h | h
  · have : ramp' (2 * L) (-x) = 0 := ramp'_of_nonpos (by positivity) (by linarith)
    rw [min_eq_right h, max_eq_left h]; unfold tq'; rw [this]; linarith
  · have a3 : L * ramp' (2 * L) (-x) ≤ -x / 2 := by
      rcases le_total (-x) (2 * L) with h2 | h2
      · rw [ramp'_mid (by positivity) (by linarith) h2]; apply le_of_eq; field_simp
      · rw [ramp'_of_ge (by positivity) h2]; linarith
    have := mul_le_mul_of_nonneg_left a3 ht
    rw [min_eq_left h, max_eq_right h]; unfold tq'; linarith

theorem run_up (hL : 0 < L) (l : List ℝ) (h0 : ∀ t ∈ l, 0 ≤ t) (hs : l.sum ≤ 1) (x : ℝ) :
    run (tq' L ρ b) x l ≤ min x 0 * (1 - l.sum / 2) + max x 0 + l.sum := by
  induction l generalizing x with
  | nil => simp [run]
  | cons t l ih =>
    have ht := h0 t (by simp)
    have hl : 0 ≤ l.sum := List.sum_nonneg fun s hs => h0 s (by simp [hs])
    rw [List.sum_cons] at hs ⊢
    have h1 := step_up (L := L) (ρ := ρ) (b := b) hL (x := x) ht (by linarith)
    have h2 := ih (fun s hs => h0 s (by simp [hs])) (by linarith) (x - t * tq' L ρ b x)
    simp only [run, smul_eq_mul]
    set y := x - t * tq' L ρ b x
    refine h2.trans ?_
    rcases le_total 0 x with h | h <;> rcases le_total 0 y with h' | h' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] at h1 ⊢
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [mul_nonneg ht hl, mul_nonneg (neg_nonneg.2 h) (mul_nonneg ht hl)]

theorem run_append (g : ℝ → ℝ) (l m : List ℝ) (x : ℝ) : run g x (l ++ m) = run g (run g x l) m := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih => simp [run, ih]

/-- Until the threshold the test counts time. -/
theorem run_count (hL : 0 < L) (hρ : 0 < ρ) (l : List ℝ) (h0 : ∀ t ∈ l, 0 ≤ t) (x : ℝ) (hx : 0 ≤ x)
    (h : x + l.sum ≤ b) : run (tq' L ρ b) x l = x + l.sum := by
  induction l generalizing x with
  | nil => simp [run]
  | cons t l ih =>
    have ht := h0 t (by simp)
    have hl : 0 ≤ l.sum := List.sum_nonneg fun s hs => h0 s (by simp [hs])
    rw [List.sum_cons] at h ⊢
    have e : tq' L ρ b x = -1 := by
      unfold tq'
      rw [ramp'_of_nonpos hρ (by linarith), ramp'_of_nonpos (by positivity) (by linarith)]; ring
    simp only [run, smul_eq_mul, e]
    rw [ih (fun s hs => h0 s (by simp [hs])) _ (by linarith) (by linarith)]; ring

/-- While little time has elapsed the steep ramp is fully active. -/
theorem run_steep (hL : 1 ≤ L) (hρ : 0 < ρ) (hb : 0 ≤ b) {a : ℝ} (ha : ρ ≤ a) (l : List ℝ)
    (h0 : ∀ t ∈ l, 0 ≤ t) (x : ℝ) (h : b + a + L * l.sum ≤ x) :
    b + a ≤ run (tq' L ρ b) x l := by
  induction l generalizing x with
  | nil => simpa [run] using h
  | cons t l ih =>
    have ht := h0 t (by simp)
    have hl : 0 ≤ l.sum := List.sum_nonneg fun s hs => h0 s (by simp [hs])
    rw [List.sum_cons] at h
    have := mul_nonneg (by linarith : 0 ≤ L) (add_nonneg ht hl)
    have e : tq' L ρ b x = -1 + L := by
      unfold tq'
      rw [ramp'_of_ge hρ (by linarith), ramp'_of_nonpos (by linarith) (by linarith)]; ring
    simp only [run, smul_eq_mul, e]
    exact ih (fun s hs => h0 s (by simp [hs])) _ (by nlinarith)

theorem local_tq (hL : 0 < L) (hρ : 0 < ρ) (hb : 0 ≤ b) :
    Local fun h => tq L ρ b (run (tq' L ρ b) 0 h) :=
  Local.of_start (by positivity) (cvx_tq hL hρ b) (fun x => tq'_bdd hL x) 0 fun h _ _ => by
    have : tq L ρ b 0 = 0 := by
      unfold tq; rw [ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]; ring
    rw [this, sub_zero]

theorem tq_lower (hL : 0 < L) (hρ : 0 < ρ) {h : List ℝ} (h0 : ∀ t ∈ h, 0 ≤ t) (hs : h.sum ≤ 1) :
    -1 ≤ tq L ρ b (run (tq' L ρ b) 0 h) := by
  have := run_up (L := L) (ρ := ρ) (b := b) hL h h0 hs 0
  simp only [min_self, max_self, zero_mul, zero_add] at this
  linarith [tq_ge (L := L) (ρ := ρ) (b := b) hL hρ (run (tq' L ρ b) 0 h)]

/-- What one test says about a schedule `pre ++ μ :: mid ++ rest` with `μ ≥ d`. -/
theorem test_main {d τ Γ : ℝ} (hd : 0 < d) (hτ : 0 < τ) (hL : L = d / (4 * τ)) (hL2 : 2 ≤ L)
    (hρ : ρ = d / 4) (hΓ : 0 ≤ Γ) (hΓL : Γ ≤ L ^ 2) {pre mid : List ℝ} {μ : ℝ}
    (hb1 : pre.sum + d / 4 ≤ b) (hb2 : b ≤ pre.sum + d / 2) (hμ : d ≤ μ) (hmid : mid.sum ≤ τ)
    (rest : List ℝ) (h0 : ∀ t ∈ pre ++ μ :: (mid ++ rest), 0 ≤ t)
    (hs : (pre ++ μ :: (mid ++ rest)).sum ≤ 1)
    (hv : tq L ρ b (run (tq' L ρ b) 0 (pre ++ μ :: (mid ++ rest))) ≤ Γ) :
    (rest = [] → L * d / 8 ≤ Γ + 1) ∧
      ∀ t rest', rest = t :: rest' → t ≤ 8 * τ / d * (4 * √Γ + 3) := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hL0 : 0 < L := by linarith
  have hLτ : L * τ = d / 4 := by rw [hL]; field_simp
  have p0 : ∀ t ∈ pre, 0 ≤ t := fun t ht => h0 t (by simp [ht])
  have m0 : ∀ t ∈ mid, 0 ≤ t := fun t ht => h0 t (by simp [ht])
  have r0 : ∀ t ∈ rest, 0 ≤ t := fun t ht => h0 t (by simp [ht])
  have hp := List.sum_nonneg p0
  have hm := List.sum_nonneg m0
  have hr := List.sum_nonneg r0
  have hb : 0 ≤ b := by linarith
  -- just after the large step
  have e1 : run (tq' L ρ b) 0 (pre ++ [μ]) = pre.sum + μ := by
    rw [run_append, run_count hL0 hρ0 pre p0 0 le_rfl (by linarith), zero_add]
    have e : tq' L ρ b pre.sum = -1 := by
      unfold tq'
      rw [ramp'_of_nonpos hρ0 (by linarith), ramp'_of_nonpos (by positivity) (by linarith)]; ring
    simp only [run, smul_eq_mul, e]; ring
  set x := run (tq' L ρ b) 0 (pre ++ μ :: mid) with hx
  have ex : x = run (tq' L ρ b) (pre.sum + μ) mid := by
    rw [hx, show pre ++ μ :: mid = (pre ++ [μ]) ++ mid by simp, run_append, e1]
  have hx1 : b + d / 4 ≤ x := by
    rw [ex]
    refine run_steep (by linarith) hρ0 hb hρ.le mid m0 _ ?_
    have := mul_le_mul_of_nonneg_left hmid hL0.le
    linarith
  have hx2 : x ≤ 1 := by
    have hs' : (pre ++ μ :: mid).sum ≤ 1 := by
      simp only [List.sum_append, List.sum_cons] at hs ⊢; linarith
    have := run_up (L := L) (ρ := ρ) (b := b) hL0 (pre ++ μ :: mid) (fun t ht => h0 t (by
      simp only [List.mem_append, List.mem_cons] at ht ⊢; tauto)) hs' 0
    simp only [min_self, max_self, zero_mul, zero_add] at this
    exact this.trans hs'
  have ey : run (tq' L ρ b) 0 (pre ++ μ :: (mid ++ rest)) = run (tq' L ρ b) x rest := by
    rw [hx, ← run_append]; simp
  rw [ey] at hv
  constructor
  · rintro rfl
    simp only [run] at hv
    have h1 := mul_le_mul_of_nonneg_left (ramp_ge hρ0 (x - b)) hL0.le
    have h2 := mul_nonneg hL0.le (ramp_nonneg (by positivity : 0 < 2 * L) (-x))
    have h3 : L * (d / 8) ≤ L * (x - b - ρ / 2) := by gcongr; rw [hρ]; linarith
    unfold tq at hv; linarith
  · rintro t rest' rfl
    by_contra hc
    push Not at hc
    have ht := r0 t (by simp)
    have hr' : 0 ≤ rest'.sum := List.sum_nonneg fun s hs => r0 s (by simp [hs])
    have hrs : rest'.sum ≤ 1 := by
      simp only [List.sum_append, List.sum_cons] at hs; linarith
    have e : tq' L ρ b x = -1 + L := by
      unfold tq'
      rw [ramp'_of_ge hρ0 (by linarith), ramp'_of_nonpos (by linarith) (by linarith)]; ring
    have h5 : 4 * √Γ + 3 < t * (L - 1) := by
      have h6 : 4 * √Γ + 3 < t * (L / 2) := by
        have := mul_lt_mul_of_pos_right hc (by positivity : 0 < L / 2)
        refine lt_of_eq_of_lt ?_ this
        rw [hL]; field_simp; norm_num
      have := mul_le_mul_of_nonneg_left (by linarith : L / 2 ≤ L - 1) ht
      linarith
    have hq := Real.sqrt_nonneg Γ
    set y := x - t * tq' L ρ b x with hy
    have hy1 : y < -(4 * √Γ + 2) := by rw [hy, e]; linarith
    have h7 := run_up (L := L) (ρ := ρ) (b := b) hL0 rest' (fun s hs => r0 s (by simp [hs])) hrs y
    rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h7
    have hrun : run (tq' L ρ b) x (t :: rest') = run (tq' L ρ b) y rest' := by
      simp [run, hy]
    rw [hrun] at hv
    set z := run (tq' L ρ b) y rest'
    have h8 : 2 * √Γ < -z := by nlinarith
    have h9 : √Γ ≤ L := (Real.sqrt_le_left hL0.le).2 hΓL
    have h10 := ramp_mono (by positivity : 0 < 2 * L) h8.le
    have h11 : L * ramp (2 * L) (2 * √Γ) = Γ := by
      rcases hq.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, ramp_of_nonpos le_rfl, mul_zero, ← Real.sq_sqrt hΓ, ← h0]; ring
      · unfold ramp
        rw [ite_eq_right (by linarith), ite_eq_left (by linarith), mul_pow, Real.sq_sqrt hΓ]
        field_simp
    have h12 := mul_le_mul_of_nonneg_left h10 hL0.le
    have h13 := mul_nonneg hL0.le (ramp_nonneg hρ0 (z - b))
    have h14 : 0 < -z := by linarith
    unfold tq at hv
    linarith

end

/-- After a step of size `≥ d` there is time `> τ₀` left, and while at most `τ₀` time has elapsed
since, each step is at most `K` times the elapsed time plus `σ`. -/
def Good (d τ₀ σ K : ℝ) (h : List ℝ) : Prop :=
  ∀ pre μ rest, h = pre ++ μ :: rest → d ≤ μ → τ₀ < rest.sum ∧
    ∀ mid t rest', rest = mid ++ t :: rest' → mid.sum ≤ τ₀ → t ≤ K * (mid.sum + σ)

theorem mem_sum_bound {ι : Type*} (l : List ι) (f : ι → ℝ) (hf : ∀ i ∈ l, -1 ≤ f i) {i : ι}
    (hi : i ∈ l) : f i ≤ (l.map f).sum + l.length := by
  have h1 : (l.map fun i => f i + 1).sum = (l.map f).sum + l.length := by
    rw [List.sum_map_add]; simp
  rw [← h1]
  have := List.single_le_sum (l := l.map fun i => f i + 1) (by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; linarith [hf j hj]) (f i + 1)
    (List.mem_map_of_mem hi)
  linarith

set_option maxHeartbeats 800000 in
/-- An average of `O(n)` tests. If its value is below `G` then the schedule is good, with
constants `K = C √n` and resolution `σ = 2^(-n)/(C n)`. -/
theorem clocks {d G : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hG : 0 ≤ G) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ w, Local w ∧ (∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → -1 ≤ w h) ∧
      ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → w h < G →
        Good d (1 / (C * n)) (1 / (C * n) * (1 / 2) ^ n) (C * √n) h := by
  set J : ℕ := ⌊4 / d⌋₊ + 3 with hJ
  set B : ℝ := 2 * J * (G + 1) with hB
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊4 / d⌋₊]
  have hB2 : 2 ≤ B := by nlinarith
  set C : ℝ := 100 * (B + 1) / d ^ 2 with hC
  have hd2 : d ^ 2 ≤ d := by nlinarith
  have hCd2 : C * d ^ 2 = 100 * (B + 1) := by rw [hC]; field_simp
  have hC0 : 0 < C := by positivity
  have hCd : 100 * (B + 1) ≤ C * d := by nlinarith
  have hC1 : 1 ≤ C := by nlinarith
  refine ⟨C, hC1, fun n hn => ?_⟩
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set τ₀ : ℝ := 1 / (C * n) with hτ₀
  have hτ0 : 0 < τ₀ := by positivity
  let τ : ℕ → ℝ := fun i => τ₀ * (1 / 2) ^ i
  let val : ℕ × ℕ → List ℝ → ℝ := fun ij h =>
    tq (d / (4 * τ ij.1)) (d / 4) (d / 4 * ij.2)
      (run (tq' (d / (4 * τ ij.1)) (d / 4) (d / 4 * ij.2)) 0 h)
  let I : List (ℕ × ℕ) := (List.range (n + 1)) ×ˢ (List.range J)
  have hIl : I.length = (n + 1) * J := by simp [I, List.length_product]
  set N : ℝ := (n + 1) * J with hN
  have hN0 : 0 < N := by positivity
  have hτi : ∀ i, 0 < τ i := fun i => by positivity
  have hNB : N * (G + 1) ≤ n * B := by
    rw [hN, hB]
    have : ((n : ℝ) + 1) ≤ 2 * n := by linarith
    have h0 : 0 ≤ (J : ℝ) * (G + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h0]
  refine ⟨fun h => (I.map fun ij => 1 / N * val ij h).sum,
    Local.sum I _ fun ij _ => (local_tq (by have := hτi ij.1; positivity) (by positivity)
      (by positivity)).smul (by positivity), fun h h0 h1 => ?_, fun h h0 h1 hw => ?_⟩
  · beta_reduce; rw [List.sum_map_mul_left]
    have h2 : ∀ ij ∈ I, -1 ≤ val ij h := fun ij _ =>
      tq_lower (by have := hτi ij.1; positivity) (by positivity) h0 h1
    have h3 : -(I.length : ℝ) ≤ (I.map fun ij => val ij h).sum := by
      have := List.sum_le_sum h2; simpa using this
    rw [hIl] at h3; push_cast at h3
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN0]; linarith
  · beta_reduce at hw
    rw [List.sum_map_mul_left, one_div, ← div_eq_inv_mul, div_lt_iff₀ hN0] at hw
    set Γ : ℝ := n * B with hΓ
    have hΓ0 : 0 ≤ Γ := by positivity
    have hval : ∀ i j, i ≤ n → j < J → val (i, j) h ≤ Γ := by
      intro i j hi hj
      have := mem_sum_bound I (fun ij => val ij h) (fun ij _ =>
        tq_lower (by have := hτi ij.1; positivity) (by positivity) h0 h1)
        (i := (i, j)) (by simp [I]; omega)
      rw [hIl] at this; push_cast at this
      linarith
    -- constants of the test at scale `τ i`
    have hLi : ∀ i, C * d * n / 4 ≤ d / (4 * τ i) := by
      intro i
      rw [le_div_iff₀ (by have := hτi i; positivity)]
      have : τ i ≤ τ₀ := mul_le_of_le_one_right hτ0.le (pow_le_one₀ (by norm_num) (by norm_num))
      calc C * d * n / 4 * (4 * τ i) ≤ C * d * n / 4 * (4 * τ₀) := by gcongr
        _ = d := by rw [hτ₀]; field_simp
    have hbig : 25 * (B + 1) * n ≤ C * d * n / 4 := by nlinarith
    have hcst : ∀ i, 2 ≤ d / (4 * τ i) ∧ Γ ≤ (d / (4 * τ i)) ^ 2 := by
      intro i
      have h2 := hbig.trans (hLi i)
      have h3 : Γ ≤ 25 * (B + 1) * n := by rw [hΓ]; nlinarith
      have h4 : 1 ≤ 25 * (B + 1) * n := by nlinarith
      constructor
      · nlinarith
      · nlinarith
    rintro pre μ rest rfl hμ
    have hp : 0 ≤ pre.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
    have hμ0 : 0 ≤ μ := by linarith
    have hr : 0 ≤ rest.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
    have hp1 : pre.sum ≤ 1 := by
      simp only [List.sum_append, List.sum_cons] at h1; linarith
    -- the threshold
    set j := ⌊pre.sum / (d / 4)⌋₊ + 2 with hj
    have hj0 := Nat.floor_le (by positivity : 0 ≤ pre.sum / (d / 4))
    have hj1 := Nat.lt_floor_add_one (pre.sum / (d / 4))
    rw [le_div_iff₀ (by positivity)] at hj0
    rw [div_lt_iff₀ (by positivity)] at hj1
    have hjJ : j < J := by
      have : ⌊pre.sum / (d / 4)⌋₊ ≤ ⌊4 / d⌋₊ := Nat.floor_le_floor (by
        rw [div_div_eq_mul_div]; gcongr; linarith)
      omega
    have hb1 : pre.sum + d / 4 ≤ d / 4 * j := by rw [hj]; push_cast; linarith
    have hb2 : d / 4 * j ≤ pre.sum + d / 2 := by rw [hj]; push_cast; linarith
    constructor
    · by_contra hc
      push Not at hc
      have h2 := (test_main hd (hτi 0) rfl (hcst 0).1 rfl hΓ0 (hcst 0).2 hb1 hb2 hμ
        (mid := rest) (by simpa [τ] using hc) [] (by simpa using h0) (by simpa using h1)
        (by simpa using hval 0 j (by omega) hjJ)).1 rfl
      have h3 : C * d * n / 4 * d / 8 ≤ d / (4 * τ 0) * d / 8 := by have := hLi 0; gcongr
      have h4 : C * d * n / 4 * d / 8 = 100 * (B + 1) * n / 32 := by rw [← hCd2]; ring
      rw [hΓ] at h2
      nlinarith
    · rintro mid t rest' rfl hmid
      have hm : 0 ≤ mid.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
      -- the scale
      obtain ⟨i, hi, hi1, hi2⟩ : ∃ i ≤ n, mid.sum ≤ τ i ∧ τ i ≤ 2 * (mid.sum + τ₀ * (1 / 2) ^ n) := by
        have hσ : 0 < τ₀ * (1 / 2 : ℝ) ^ n := by positivity
        by_cases h2 : mid.sum ≤ τ n
        · exact ⟨n, le_rfl, h2, by simp only [τ]; linarith⟩
        · classical
          have hex : ∃ i, ¬ mid.sum ≤ τ i := ⟨n, h2⟩
          have h3 := Nat.find_spec hex
          have h4 : Nat.find hex ≤ n := Nat.find_min' hex h2
          obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
            refine Nat.exists_eq_succ_of_ne_zero fun h5 => ?_
            rw [h5] at h3; exact h3 (by simpa [τ] using hmid)
          have h6 : mid.sum ≤ τ i := by
            by_contra h7; exact Nat.find_min hex (by omega) h7
          rw [hi] at h3
          push Not at h3
          refine ⟨i, by omega, h6, ?_⟩
          have : τ (i + 1) = τ i / 2 := by simp only [τ, pow_succ]; ring
          linarith
      have h2 := (test_main hd (hτi i) rfl (hcst i).1 rfl hΓ0 (hcst i).2 hb1 hb2 hμ hi1
        (t :: rest') h0 h1 (hval i j hi hjJ)).2 t rest' rfl
      have h3 : √Γ ≤ √n * B := by
        rw [hΓ, Real.sqrt_mul (by positivity)]
        gcongr
        exact (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
      have h4 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnr
      have h5 : 4 * √Γ + 3 ≤ √n * (4 * B + 3) := by linarith
      set z := mid.sum + τ₀ * (1 / 2) ^ n
      have hz : 0 ≤ z := by positivity
      calc t ≤ 8 * τ i / d * (4 * √Γ + 3) := h2
        _ ≤ 8 * (2 * z) / d * (√n * (4 * B + 3)) := by gcongr
        _ = 16 * (4 * B + 3) / d * √n * z := by ring
        _ ≤ C * √n * z := by
            have : 16 * (4 * B + 3) / d ≤ C := by rw [div_le_iff₀ hd]; linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)) hz

end Lower

#print axioms Lower.clocks
