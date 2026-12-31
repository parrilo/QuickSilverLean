import Mathlib

/-! # Integer arithmetic with outward rounding

The only analytic primitive is an upper bound `logU` for `2^40 log (n/m)`. Exponentials and powers
are guessed by unverified integer code and then checked through `logU`. -/

namespace Lower.Fix

/-- The scale. -/
def S : ℤ := 2 ^ 40

theorem S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

/-- Rounding up. -/
def cd (a b : ℤ) : ℤ := -((-a) / b)

theorem fd_le (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']; exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem le_cd (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ (cd a b : ℤ) := by
  have := fd_le (-a) hb
  unfold cd
  push_cast at this ⊢
  rw [neg_div] at this; linarith

/-- `log (1 + d) ≤ d - d²/2 + d³/3` for every `d > -1`. -/
theorem log_cubic {d : ℝ} (hd : -1 < d) : Real.log (1 + d) ≤ d - d ^ 2 / 2 + d ^ 3 / 3 := by
  have hf : ∀ x ∈ Set.Ioi (-1 : ℝ), HasDerivAt (fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
      (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx' : 0 < 1 + x := by have : -1 < x := hx; linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have := ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2)).add
      (((hasDerivAt_id x).pow 3).div_const 3)).sub (h1.log hx'.ne'))
    refine this.congr_deriv ?_
    simp; field_simp; ring
  have hc : ∀ x ∈ Set.Ioi (-1 : ℝ), ContinuousWithinAt
      (fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) (Set.Ioi (-1)) x :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) = (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) 0 := by simp
  suffices h : (0 : ℝ) ≤ (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) d by
    simp only at h; linarith
  rw [h0]
  rcases le_total 0 d with h | h
  · have m : MonotoneOn (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x hx => (hf x (by have : (0:ℝ) ≤ x := hx; exact Set.mem_Ioi.2 (by linarith))).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (by have : (0:ℝ) ≤ x := interior_subset hx; exact Set.mem_Ioi.2 (by linarith))).hasDerivWithinAt) ?_
      intro x hx
      have : (0:ℝ) ≤ x := interior_subset hx
      positivity
    exact m Set.self_mem_Ici h h
  · have m : AntitoneOn (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
        (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (interior_subset hx).1).hasDerivWithinAt) ?_
      intro x hx
      obtain ⟨h1, h2⟩ := interior_subset hx
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by linarith)
    exact m ⟨hd, h⟩ ⟨by norm_num, le_rfl⟩ h

/-- `log (1 + d) ≤ d - d²/2 + d³/3 - d⁴/4 + d⁵/5` for every `d > -1`. -/
theorem log_quintic {d : ℝ} (hd : -1 < d) : Real.log (1 + d) ≤ d - d ^ 2 / 2 + d ^ 3 / 3 - d ^ 4 / 4 + d ^ 5 / 5 := by
  have hf : ∀ x ∈ Set.Ioi (-1 : ℝ), HasDerivAt (fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - Real.log (1 + x))
      (x ^ 5 / (1 + x)) x := by
    intro x hx
    have hx' : 0 < 1 + x := by have : -1 < x := hx; linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have := ((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2)).add
      (((hasDerivAt_id x).pow 3).div_const 3)).sub (((hasDerivAt_id x).pow 4).div_const 4)).add
      (((hasDerivAt_id x).pow 5).div_const 5)).sub (h1.log hx'.ne'))
    refine this.congr_deriv ?_
    simp; field_simp; ring
  have hc : ∀ x ∈ Set.Ioi (-1 : ℝ), ContinuousWithinAt
      (fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - Real.log (1 + x)) (Set.Ioi (-1)) x :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) = (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - Real.log (1 + x)) 0 := by simp
  suffices h : (0 : ℝ) ≤ (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - Real.log (1 + x)) d by
    simp only at h; linarith
  rw [h0]
  rcases le_total 0 d with h | h
  · have m : MonotoneOn (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - Real.log (1 + x)) (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x hx => (hf x (by have : (0:ℝ) ≤ x := hx; exact Set.mem_Ioi.2 (by linarith))).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (by have : (0:ℝ) ≤ x := interior_subset hx; exact Set.mem_Ioi.2 (by linarith))).hasDerivWithinAt) ?_
      intro x hx
      have : (0:ℝ) ≤ x := interior_subset hx
      positivity
    exact m Set.self_mem_Ici h h
  · have m : AntitoneOn (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - Real.log (1 + x)) (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
        (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (interior_subset hx).1).hasDerivWithinAt) ?_
      intro x hx
      obtain ⟨h1, h2⟩ := interior_subset hx
      exact div_nonpos_of_nonpos_of_nonneg (by
        have : x ^ 5 = x * (x ^ 2) ^ 2 := by ring
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg h2 (by positivity)) (by linarith)
    exact m ⟨hd, h⟩ ⟨by norm_num, le_rfl⟩ h

/-- `2^40 (d - d²/2 + d³/3)`, rounded up, for `d = a / 2^40`. -/
def cub (a : ℤ) : ℤ := cd (6 * a * S * S - 3 * a * a * S + 2 * a * a * a) (6 * S * S)

theorem cub_sound {a : ℤ} {z : ℝ} (hz : 0 < z) (h : (z - 1) * S ≤ a) : Real.log z * S ≤ cub a := by
  have hS := S_pos
  have h1 : 0 < 1 + (a : ℝ) / S := by
    have : z - 1 ≤ a / S := by rw [le_div_iff₀ hS]; exact h
    linarith
  have h2 : Real.log z ≤ Real.log (1 + (a : ℝ) / S) := by
    refine Real.log_le_log hz ?_
    have : z - 1 ≤ a / S := by rw [le_div_iff₀ hS]; exact h
    linarith
  have h3 := log_cubic (d := (a : ℝ) / S) (by linarith)
  have h4 := le_cd (6 * a * S * S - 3 * a * a * S + 2 * a * a * a) (b := 6 * S * S) (by norm_num [S])
  refine le_trans ?_ h4
  calc Real.log z * S ≤ (a / S - (a / S) ^ 2 / 2 + (a / S) ^ 3 / 3) * S := by gcongr; linarith
    _ = _ := by push_cast; field_simp; ring

/-- `2^40 (d - d²/2 + d³/3 - d⁴/4 + d⁵/5)`, rounded up, for `d = a / 2^40`. -/
def qui (a : ℤ) : ℤ := cd (60 * a * S ^ 4 - 30 * a ^ 2 * S ^ 3 + 20 * a ^ 3 * S ^ 2 - 15 * a ^ 4 * S + 12 * a ^ 5) (60 * S ^ 4)

theorem qui_sound {a : ℤ} {z : ℝ} (hz : 0 < z) (h : (z - 1) * S ≤ a) : Real.log z * S ≤ qui a := by
  have hS := S_pos
  have h1 : 0 < 1 + (a : ℝ) / S := by
    have : z - 1 ≤ a / S := by rw [le_div_iff₀ hS]; exact h
    linarith
  have h2 : Real.log z ≤ Real.log (1 + (a : ℝ) / S) := by
    refine Real.log_le_log hz ?_
    have : z - 1 ≤ a / S := by rw [le_div_iff₀ hS]; exact h
    linarith
  have h3 := log_quintic (d := (a : ℝ) / S) (by linarith)
  have h4 := le_cd (60 * a * S ^ 4 - 30 * a ^ 2 * S ^ 3 + 20 * a ^ 3 * S ^ 2 - 15 * a ^ 4 * S + 12 * a ^ 5) (b := 60 * S ^ 4) (by norm_num [S])
  refine le_trans ?_ h4
  calc Real.log z * S ≤ (a / S - (a / S) ^ 2 / 2 + (a / S) ^ 3 / 3 - (a / S) ^ 4 / 4 + (a / S) ^ 5 / 5) * S := by gcongr; linarith
    _ = _ := by push_cast; field_simp; ring

/-- Upper bounds for `2^40 log ((256 + i) / 256)`. -/
def LT : ℕ → ℤ
  | 0 => 0
  | i + 1 => LT i + qui (cd S (256 + i))

theorem LT_sound (i : ℕ) : Real.log ((256 + i) / 256) * S ≤ LT i := by
  induction i with
  | zero => simp [LT]
  | succ i ih =>
    have h0 : (0 : ℝ) < 256 + i := by positivity
    have e : Real.log ((256 + ((i + 1 : ℕ) : ℝ)) / 256)
        = Real.log ((256 + i) / 256) + Real.log ((256 + i + 1) / (256 + i)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; push_cast; field_simp; ring
    have h1 : Real.log ((256 + i + 1) / (256 + i)) * S ≤ qui (cd S (256 + i)) := by
      refine qui_sound (by positivity) (le_trans (le_of_eq ?_) (le_cd S (by positivity)))
      push_cast; field_simp; ring
    rw [e, add_mul]; unfold LT; push_cast; linarith

/-- The table, computed once. -/
def tabGo : ℕ → ℤ → ℕ → Array ℤ → Array ℤ
  | 0, _, _, A => A
  | n + 1, v, i, A => tabGo n (v + qui (cd S (256 + i))) (i + 1) (A.push v)

def tab : Array ℤ := tabGo 257 0 0 #[]

theorem tabGo_sound (n : ℕ) : ∀ (i : ℕ) (A : Array ℤ), A.size = i → (∀ k (h : k < A.size), A[k] = LT k) →
    ∀ k (h : k < (tabGo n (LT i) i A).size), (tabGo n (LT i) i A)[k] = LT k := by
  induction n with
  | zero => intro i A _ hA; simpa [tabGo] using hA
  | succ n ih =>
    intro i A hs hA
    have := ih (i + 1) (A.push (LT i)) (by simp [hs]) (by
      intro k h
      rw [Array.getElem_push]
      split_ifs with h2
      · exact hA k h2
      · have : k = i := by simp at h; omega
        rw [this])
    exact this

theorem tab_sound (k : ℕ) (h : k < tab.size) : tab[k] = LT k :=
  tabGo_sound 257 0 #[] rfl (by simp) k h

theorem tabGo_size (n : ℕ) : ∀ v i (A : Array ℤ), (tabGo n v i A).size = A.size + n := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro v i A; rw [tabGo, ih]; simp; omega

theorem tab_size : tab.size = 257 := by unfold tab; rw [tabGo_size]; rfl

theorem tab_get (i : ℕ) (hi : i < 257) : tab.getD i 0 = LT i := by
  have h : i < tab.size := by rw [tab_size]; exact hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some, tab_sound]

theorem LT_two : Real.log 2 * S ≤ LT 256 := by
  have := LT_sound 256
  rwa [show ((256 : ℝ) + ((256 : ℕ) : ℝ)) / 256 = 2 by norm_num] at this

attribute [irreducible] tab LT

/-- Lower bound for `2^40 log 2`. -/
def L2 : ℤ := 762123384499

theorem L2_sound : (L2 : ℝ) ≤ Real.log 2 * S := by
  have := Real.log_two_gt_d9
  norm_num [L2, S] at *; linarith

/-- Upper bound for `2^40 log (n / m)`; `A` is the table `tab`. -/
def logU (A : Array ℤ) (n m : ℕ) : ℤ :=
  let i₀ := Nat.log2 n; let j₀ := Nat.log2 m
  let (u, v) := if j₀ ≤ i₀ then (n, m <<< (i₀ - j₀)) else (n <<< (j₀ - i₀), m)
  let (u, up, dn) := if u < v then (2 * u, i₀, j₀ + 1) else (u, i₀, j₀)
  let i := min 255 (256 * u / v - 256)
  let d := cd (S * (256 * u - v * (256 + i))) (v * (256 + i))
  A.getD i 0 + cub d + (if dn ≤ up then ((up - dn : ℕ) : ℤ) * A.getD 256 0 else -((dn - up : ℕ) : ℤ) * L2)

theorem logU_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : Real.log ((n : ℝ) / m) * S ≤ logU tab n m := by
  have hS := S_pos
  -- the scaled pair represents the quotient
  have core : ∀ u v up dn : ℕ, 0 < u → 0 < v → (n : ℝ) / m = u / v * (2 ^ up / 2 ^ dn) →
      Real.log ((n : ℝ) / m) * S ≤ tab.getD (min 255 (256 * u / v - 256)) 0
        + cub (cd (S * (256 * u - v * (256 + (min 255 (256 * u / v - 256) : ℕ))))
          (v * (256 + (min 255 (256 * u / v - 256) : ℕ))))
        + (if dn ≤ up then ((up - dn : ℕ) : ℤ) * tab.getD 256 0 else -((dn - up : ℕ) : ℤ) * L2 : ℤ) := by
    intro u v up dn hu hv e
    set i := min 255 (256 * u / v - 256)
    have hi : i < 257 := by omega
    clear_value i
    have hu' : (0 : ℝ) < u := by exact_mod_cast hu
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    have hI : (0 : ℝ) < 256 + i := by positivity
    have e2 : Real.log ((n : ℝ) / m) = Real.log ((256 + i) / 256)
        + Real.log (256 * u / (v * (256 + i))) + (up * Real.log 2 - dn * Real.log 2) := by
      rw [e, Real.log_mul (by positivity) (by positivity), Real.log_div (x := 2 ^ up) (by positivity)
        (by positivity), Real.log_pow, Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      congr 2; field_simp
    have h1 := LT_sound i
    have h2 : Real.log (256 * u / (v * (256 + i))) * S
        ≤ cub (cd (S * (256 * u - v * (256 + (i : ℕ)))) (v * (256 + (i : ℕ)))) := by
      refine cub_sound (by positivity) (le_trans (le_of_eq ?_) (le_cd _ (by positivity)))
      push_cast; field_simp
    have h3 : (up * Real.log 2 - dn * Real.log 2) * S
        ≤ (if dn ≤ up then ((up - dn : ℕ) : ℤ) * tab.getD 256 0 else -((dn - up : ℕ) : ℤ) * L2 : ℤ) := by
      split_ifs with h
      · rw [tab_get 256 (by norm_num)]
        have := LT_two
        generalize LT 256 = w at this ⊢
        have h4 : (0 : ℝ) ≤ ((up - dn : ℕ) : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left this h4
        push_cast [Nat.cast_sub h] at this ⊢
        linarith
      · have := L2_sound
        have h4 : (0 : ℝ) ≤ ((dn - up : ℕ) : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left this h4
        push_cast [Nat.cast_sub (by omega : up ≤ dn)] at this ⊢
        linarith
    rw [e2, tab_get i hi, add_mul, add_mul]
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the two possible scalings, before the final doubling
  have fin : ∀ u v up dn : ℕ, 0 < u → 0 < v → (n : ℝ) / m = u / v * (2 ^ up / 2 ^ dn) →
      ∀ q : ℕ × ℕ × ℕ, q = (if u < v then (2 * u, up, dn + 1) else (u, up, dn)) →
      Real.log ((n : ℝ) / m) * S ≤ tab.getD (min 255 (256 * q.1 / v - 256)) 0
        + cub (cd (S * (256 * q.1 - v * (256 + (min 255 (256 * q.1 / v - 256) : ℕ))))
          (v * (256 + (min 255 (256 * q.1 / v - 256) : ℕ))))
        + (if q.2.2 ≤ q.2.1 then ((q.2.1 - q.2.2 : ℕ) : ℤ) * tab.getD 256 0
            else -((q.2.2 - q.2.1 : ℕ) : ℤ) * L2 : ℤ) := by
    intro u v up dn hu hv e q hq
    by_cases h : u < v
    · rw [ite_eq_left h] at hq
      subst hq
      refine core (2 * u) v up (dn + 1) (by omega) hv ?_
      rw [e]; push_cast; rw [pow_succ]; field_simp
    · rw [ite_eq_right h] at hq
      subst hq
      exact core u v up dn hu hv e
  unfold logU
  by_cases h : Nat.log2 m ≤ Nat.log2 n
  · have := fin n (m <<< (Nat.log2 n - Nat.log2 m)) (Nat.log2 n) (Nat.log2 m) hn
      (by rw [Nat.shiftLeft_eq]; positivity) (by
        have e : (2 : ℝ) ^ Nat.log2 n = 2 ^ (Nat.log2 n - Nat.log2 m) * 2 ^ Nat.log2 m := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.shiftLeft_eq, e]; push_cast; field_simp) _ rfl
    simp only [h, ite_true]
    refine this.trans (le_of_eq ?_)
    push_cast; rfl
  · have := fin (n <<< (Nat.log2 m - Nat.log2 n)) m (Nat.log2 n) (Nat.log2 m)
      (by rw [Nat.shiftLeft_eq]; positivity) hm (by
        have e : (2 : ℝ) ^ Nat.log2 m = 2 ^ (Nat.log2 m - Nat.log2 n) * 2 ^ Nat.log2 n := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.shiftLeft_eq, e]; push_cast; field_simp) _ rfl
    simp only [h, ite_false]
    refine this.trans (le_of_eq ?_)
    push_cast; rfl

/-- Lower bound for `2^40 log (n / m)`. -/
def logL (A : Array ℤ) (n m : ℕ) : ℤ := -logU A m n

theorem logL_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : (logL tab n m : ℝ) ≤ Real.log ((n : ℝ) / m) * S := by
  have := logU_sound hm hn
  have e : Real.log ((n : ℝ) / m) = -Real.log ((m : ℝ) / n) := by rw [← Real.log_inv, inv_div]
  rw [e]; unfold logL; push_cast; linarith

#eval (logU tab 3 2, logL tab 3 2, logU tab 1 1000, logL tab 1 1000)

end Lower.Fix
#print axioms Lower.Fix.logU_sound
