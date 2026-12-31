import LeanCertificates.Lower.Knot
import LeanCertificates.Lower.Grid

/-! # A checker for the three auxiliary integrals

It bounds `∑ x^(-p) uf(x)` over a fine geometric grid, for rational mode parameters. -/

open Finset

namespace Lower.Fix

def sumZ (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => sumZ f n (acc + f n)

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : ∀ acc, sumZ f n acc = acc + ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => intro acc; rw [sumZ, ih, sum_range_succ]; ring

def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allB f n

theorem allB_sound {f : ℕ → Bool} {n : ℕ} (h : allB f n = true) : ∀ a < n, f a = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [allB, Bool.and_eq_true] at h
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h' | rfl
    · exact ih h.2 a h'
    · exact h.1

/-- Upper bound for `2^40 c x^b / (2 j! b) · exp(-y)/H(y)`, `b = j + 3`, `c = u / v`. -/
def term (q : ℕ) (y x : Knot) (j : ℕ) (u : ℤ) (v : ℕ) : ℤ :=
  cd (S * q * (2 * y.m ^ 2) * u * x.n ^ (j + 3)) (2 ^ y.e * y.H2 * v * x.m ^ (j + 3) * (2 * (j.factorial * (j + 3))))

/-- Mode coefficients `u / v`, as a list starting at mode `j`. -/
def terms (k0 k1 : Knot) : List (ℤ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (u, v) :: l, j => (if 0 ≤ u then term k0.qh k0 k1 j u v else term k1.ql k1 k0 j u v) + terms k0 k1 l (j + 1)

/-- Upper bound for `2^40 (a r + ∑ co_j cc_j / H)` on `[k0.x, k1.x]`. -/
def ufU (k0 k1 : Knot) (a : ℤ × ℕ) (co : List (ℤ × ℕ)) : ℤ :=
  cd ((if 0 ≤ a.1 then S - k1.QL else S - k0.QH) * a.1) a.2 + terms k0 k1 co 0

theorem cc_eq (x : ℝ) (j : ℕ) :
    cc x j / Hq x = (1 - rq x) * (x ^ (j + 3) / (2 * (j.factorial * (j + 3)))) := by
  rw [one_sub_rq]; unfold cc; ring

theorem term_eq {y x : Knot} (hy : 0 < y.m) (hx : 0 < x.m) (q j : ℕ) (u : ℤ) {v : ℕ} (hv : 0 < v) :
    (q : ℝ) / 2 ^ y.e / Hq y.x * ((x.x) ^ (j + 3) / (2 * (j.factorial * (j + 3)))) * (u / v) * S
      ≤ term q y x j u v := by
  have hH := H2_pos hy
  have := Hq_pos y.x
  have hy' : (0 : ℝ) < y.m := by exact_mod_cast hy
  have hx' : (0 : ℝ) < x.m := by exact_mod_cast hx
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  refine le_trans (le_of_eq ?_) (le_cd _ (by positivity))
  push_cast
  have ex : x.x = x.n / x.m := rfl
  rw [H2_eq hy, ex, div_pow]
  field_simp
where
  H2_pos {k : Knot} (hm : 0 < k.m) : 0 < k.H2 := Knot.H2_pos hm
  H2_eq {k : Knot} (hm : 0 < k.m) : (k.H2 : ℝ) = 2 * k.m ^ 2 * Hq k.x := Knot.H2_eq hm

theorem terms_sound {k0 k1 : Knot} (h0 : k0.Sound) (h1 : k1.Sound) {x : ℝ} (a : k0.x ≤ x) (b : x ≤ k1.x)
    (l : List (ℤ × ℕ)) (hl : ∀ c ∈ l, 0 < c.2) : ∀ j₀ : ℕ,
    (∑ j ∈ range l.length, ((l.getD j (0, 1)).1 / (l.getD j (0, 1)).2 : ℝ) * (cc x (j₀ + j) / Hq x)) * S
      ≤ terms k0 k1 l j₀ := by
  have hS := S_pos
  have hx0 : 0 < k0.x := div_pos (by exact_mod_cast h0.n0) (by exact_mod_cast h0.m0)
  have hx : 0 < x := hx0.trans_le a
  induction l with
  | nil => intro j₀; simp [terms]
  | cons c l ih =>
    intro j₀
    obtain ⟨u, v⟩ := c
    have hv : 0 < v := hl (u, v) (by simp)
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    have h := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (j₀ + 1)
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [sum_congr rfl fun j _ => by rw [show j₀ + (j + 1) = j₀ + 1 + j by ring]]
    rw [add_mul, terms, Int.cast_add, add_comm]
    refine add_le_add ?_ h
    rw [cc_eq]
    have hd : (0 : ℝ) < 2 * (j₀.factorial * (j₀ + 3)) := by positivity
    split_ifs with hu
    · refine le_trans ?_ (term_eq h0.m0 h1.m0 k0.qh j₀ u hv)
      have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
      have q1 : 1 - rq x ≤ (k0.qh : ℝ) / 2 ^ k0.e / Hq k0.x := by
        have := rq_mono a
        have h2 := one_sub_rq k0.x
        have := Hq_pos k0.x
        calc 1 - rq x ≤ 1 - rq k0.x := by linarith
          _ = _ := h2
          _ ≤ _ := by gcongr; exact h0.q2
      have q0 : 0 ≤ 1 - rq x := by linarith [rq_le_one (x := x)]
      have := Hq_pos k0.x
      calc _ = (1 - rq x) * (x ^ (j₀ + 3) / (2 * (j₀.factorial * (j₀ + 3)))) * (u / v) * S := by ring
        _ ≤ _ := by gcongr
    · refine le_trans ?_ (term_eq h1.m0 h0.m0 k1.ql j₀ u hv)
      have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hu).le
      have q1 : (k1.ql : ℝ) / 2 ^ k1.e / Hq k1.x ≤ 1 - rq x := by
        have := rq_mono b
        have h2 := one_sub_rq k1.x
        have := Hq_pos k1.x
        calc _ ≤ Real.exp (-k1.x) / Hq k1.x := by gcongr; exact h1.q1
          _ = _ := h2.symm
          _ ≤ _ := by linarith
      have h3 : (k1.ql : ℝ) / 2 ^ k1.e / Hq k1.x * (k0.x ^ (j₀ + 3) / (2 * (j₀.factorial * (j₀ + 3))))
          ≤ (1 - rq x) * (x ^ (j₀ + 3) / (2 * (j₀.factorial * (j₀ + 3)))) := by
        have := Hq_pos k1.x
        have q0 : 0 ≤ 1 - rq x := by linarith [rq_le_one (x := x)]
        gcongr
      have h4 : (u / v : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu' hv'.le
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right h3 h4) hS.le
      linarith

/-- The mode parameters as real numbers. -/
noncomputable def lvR (a : ℤ × ℕ) (co : List (ℤ × ℕ)) (j : ℕ) : ℝ :=
  a.1 / a.2 + (co.getD j (0, 1)).1 / (co.getD j (0, 1)).2

theorem ufU_sound {k0 k1 : Knot} (h0 : k0.Sound) (h1 : k1.Sound) {x : ℝ} (a : k0.x ≤ x) (b : x ≤ k1.x)
    {A : ℤ × ℕ} (hA : 0 < A.2) {co : List (ℤ × ℕ)} (hl : ∀ c ∈ co, 0 < c.2) :
    uf co.length (lvR A co) (A.1 / A.2) x * S ≤ ufU k0 k1 A co := by
  have hS := S_pos
  have hA' : (0 : ℝ) < A.2 := by exact_mod_cast hA
  have h := terms_sound h0 h1 a b co hl 0
  have q0 := Knot.Q_sound h0
  have q1 := Knot.Q_sound h1
  have r0 := rq_mono a
  have r1 := rq_mono b
  unfold uf ufU lvR
  rw [add_mul]; push_cast
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (le_cd _ (by exact_mod_cast hA))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine (div_le_div_iff_of_pos_right (by exact_mod_cast hA')).2 ?_
    push_cast
    split_ifs with hu
    · have hu' : (0 : ℝ) ≤ A.1 := by exact_mod_cast hu
      have : rq x * S ≤ S - k1.QL := by nlinarith [q1.1]
      nlinarith [mul_le_mul_of_nonneg_right this hu']
    · have hu' : (A.1 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hu).le
      have : (S - k0.QH : ℝ) ≤ rq x * S := by nlinarith [q0.2]
      nlinarith [mul_le_mul_of_nonpos_right this hu']
  · refine le_trans (le_of_eq ?_) h
    congr 1
    exact sum_congr rfl fun j _ => by rw [zero_add]; ring

/-- One bin: upper bound for `2^40 ∫ x^(-p) uf dx/x`. -/
def bin (A : Array ℤ) (a : ℤ × ℕ) (co : List (ℤ × ℕ)) (k0 k1 : Knot) : ℤ :=
  let T := ufU k0 k1 a co
  if 0 ≤ T then cd (T * k0.wh * logU A (k1.n * k0.m) (k1.m * k0.n)) (S * S)
  else cd (T * k1.wl * logL A (k1.n * k0.m) (k1.m * k0.n)) (S * S)

theorem bin_sound {k0 k1 : Knot} (h0 : k0.Sound) (h1 : k1.Sound)     {A : ℤ × ℕ} (hA : 0 < A.2) {co : List (ℤ × ℕ)} (hl : ∀ c ∈ co, 0 < c.2) :
    ∃ H : ℝ, (∀ x, k0.x ≤ x → x ≤ k1.x →
        x ^ (-(66783 / 100000) : ℝ) * uf co.length (lvR A co) (A.1 / A.2) x ≤ H) ∧
      H * (Real.log k1.x - Real.log k0.x) * S ≤ bin tab A co k0 k1 := by
  have hS := S_pos
  have hS40 : (S : ℝ) = 2 ^ 40 := by norm_num [S]
  have n0 : (0 : ℝ) < k0.n := by exact_mod_cast h0.n0
  have n1 : (0 : ℝ) < k1.n := by exact_mod_cast h1.n0
  have m0 : (0 : ℝ) < k0.m := by exact_mod_cast h0.m0
  have m1 : (0 : ℝ) < k1.m := by exact_mod_cast h1.m0
  have hx0 : 0 < k0.x := div_pos n0 m0
  have hx1 : 0 < k1.x := div_pos n1 m1
  have lU := logU_sound (n := k1.n * k0.m) (m := k1.m * k0.n) (Nat.mul_pos h1.n0 h0.m0) (Nat.mul_pos h1.m0 h0.n0)
  have lL := logL_sound (n := k1.n * k0.m) (m := k1.m * k0.n) (Nat.mul_pos h1.n0 h0.m0) (Nat.mul_pos h1.m0 h0.n0)
  have e : ((k1.n * k0.m : ℕ) : ℝ) / ((k1.m * k0.n : ℕ) : ℝ) = k1.x / k0.x := by
    unfold Knot.x; push_cast; field_simp
  rw [e, Real.log_div hx1.ne' hx0.ne'] at lU lL
  unfold bin
  simp only []
  have hSS : (0 : ℤ) < S * S := by norm_num [S]
  have w1 := h1.w1
  have w2 := h0.w2
  rw [← hS40] at w1 w2
  split_ifs with hT
  · have hT' : (0 : ℝ) ≤ ufU k0 k1 A co := by exact_mod_cast hT
    refine ⟨ufU k0 k1 A co / S * (k0.wh / S), fun x a b => ?_, ?_⟩
    · have hx : 0 < x := hx0.trans_le a
      have h2 := ufU_sound h0 h1 a b hA hl
      rw [← le_div_iff₀ hS] at h2
      have h3 : x ^ (-(66783 / 100000) : ℝ) ≤ k0.wh / S :=
        (Real.rpow_le_rpow_of_nonpos hx0 a (by norm_num)).trans w2
      calc _ ≤ x ^ (-(66783 / 100000) : ℝ) * (ufU k0 k1 A co / S) := by gcongr
        _ ≤ k0.wh / S * (ufU k0 k1 A co / S) := by gcongr
        _ = _ := mul_comm _ _
    · refine le_trans ?_ (le_cd _ hSS)
      calc _ = ufU k0 k1 A co / S * (k0.wh / S) * ((Real.log k1.x - Real.log k0.x) * S) := by ring
        _ ≤ ufU k0 k1 A co / S * (k0.wh / S) * logU tab (k1.n * k0.m) (k1.m * k0.n) := by gcongr
        _ = _ := by push_cast; field_simp
  · have hT' : (ufU k0 k1 A co : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hT).le
    have hq : (ufU k0 k1 A co / S : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hT' hS.le
    refine ⟨ufU k0 k1 A co / S * (k1.wl / S), fun x a b => ?_, ?_⟩
    · have hx : 0 < x := hx0.trans_le a
      have h2 := ufU_sound h0 h1 a b hA hl
      rw [← le_div_iff₀ hS] at h2
      have h3 : k1.wl / S ≤ x ^ (-(66783 / 100000) : ℝ) :=
        w1.trans (Real.rpow_le_rpow_of_nonpos hx b (by norm_num))
      have hxp : 0 ≤ x ^ (-(66783 / 100000) : ℝ) := (Real.rpow_pos_of_pos hx _).le
      calc _ ≤ x ^ (-(66783 / 100000) : ℝ) * (ufU k0 k1 A co / S) := by gcongr
        _ = (ufU k0 k1 A co / S) * x ^ (-(66783 / 100000) : ℝ) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonpos_left h3 hq
    · refine le_trans ?_ (le_cd _ hSS)
      have hq2 : (ufU k0 k1 A co / S * (k1.wl / S) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hq (by positivity)
      calc _ = ufU k0 k1 A co / S * (k1.wl / S) * ((Real.log k1.x - Real.log k0.x) * S) := by ring
        _ ≤ ufU k0 k1 A co / S * (k1.wl / S) * logL tab (k1.n * k0.m) (k1.m * k0.n) :=
            mul_le_mul_of_nonpos_left lL hq2
        _ = _ := by push_cast; field_simp

end Lower.Fix
