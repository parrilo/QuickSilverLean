import Mathlib

/-!
# Positive semidefiniteness of signed graph Laplacians by rounded elimination

`w :: R` stores the integer weights from the first vertex to the later ones, then the same for
the remaining vertices. The form is `∑_{i<j} w_ij (v_i - v_j)²`; weights can be negative.
Eliminating a vertex of positive pivot `d = ∑_j w_j` adds `w_j w_k / d` to the edge `jk`.
Rounding down only decreases the form.
-/

namespace Laplacian

abbrev Tri := List (List ℤ)

/-- `∑_j w_j (x - v_j)²` -/
def star : List ℤ → ℝ → List ℝ → ℝ
  | a :: w, x, y :: v => a * (x - y) ^ 2 + star w x v
  | _, _, _ => 0

def form : Tri → List ℝ → ℝ
  | w :: R, x :: v => star w x v + form R v
  | _, _ => 0

def addRow (d a : ℤ) : List ℤ → List ℤ → List ℤ
  | b :: w, x :: r => (x + a * b / d) :: addRow d a w r
  | _, _ => []

def update (d : ℤ) : List ℤ → Tri → Tri
  | a :: w, r :: R => (if a = 0 then r else addRow d a w r) :: update d w R
  | _, _ => []

/-- Triangular shape: row `i` has one entry for each later vertex. -/
def shape : Tri → Bool
  | [] => true
  | w :: R => decide (w.length = R.length) && shape R

def elim : ℕ → Tri → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, w :: R =>
    if w.all (· = 0) then elim n R else
      decide (0 < w.sum) && elim n (update w.sum w R)

def check (R : Tri) : Bool := shape R && elim R.length R

/-- `∑_{j<k} w_j w_k (v_j - v_k)²` -/
def pairs : List ℤ → List ℝ → ℝ
  | a :: w, y :: v => a * star w y v + pairs w v
  | _, _ => 0

def lin : List ℤ → ℝ → List ℝ → ℝ
  | a :: w, x, y :: v => a * (x - y) + lin w x v
  | _, _, _ => 0

theorem star_shift (w : List ℤ) (x y : ℝ) (v : List ℝ) (h : w.length = v.length) :
    star w y v = star w x v - 2 * (x - y) * lin w x v + (w.sum : ℝ) * (x - y) ^ 2 := by
  induction w generalizing v with
  | nil => cases v <;> simp [star, lin]
  | cons a w ih =>
    cases v with
    | nil => simp at h
    | cons z v =>
      simp only [star, lin, List.sum_cons, Int.cast_add, ih v (by simpa using h)]
      ring

/-- The elimination identity. -/
theorem complete_square (w : List ℤ) (x : ℝ) (v : List ℝ) (h : w.length = v.length) :
    (w.sum : ℝ) * star w x v = lin w x v ^ 2 + pairs w v := by
  induction w generalizing v with
  | nil => cases v <;> simp [star, lin, pairs]
  | cons a w ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have h' : w.length = v.length := by simpa using h
      have h1 := ih v h'
      simp only [star, lin, pairs, List.sum_cons, Int.cast_add, star_shift w x y v h']
      linear_combination h1

theorem star_addRow {d a : ℤ} (hd : 0 < d) (w r : List ℤ) (y : ℝ) (v : List ℝ)
    (h : w.length = r.length) (h' : r.length = v.length) :
    star (addRow d a w r) y v ≤ star r y v + a * star w y v / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  induction w generalizing r v with
  | nil =>
    cases r with
    | nil => simp [addRow, star]
    | cons _ _ => simp at h
  | cons b w ih =>
    cases r with
    | nil => simp at h
    | cons x r =>
      cases v with
      | nil => simp at h'
      | cons z v =>
        have h1 := ih r v (by simpa using h) (by simpa using h')
        have h2 : ((a * b / d : ℤ) : ℝ) ≤ a * b / d := by
          rw [le_div_iff₀ hd']
          exact_mod_cast Int.ediv_mul_le (a * b) hd.ne'
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (y - z))
        simp only [addRow, star, Int.cast_add]
        have h4 : (a : ℝ) * (b * (y - z) ^ 2 + star w y v) / d
            = a * b / d * (y - z) ^ 2 + a * star w y v / d := by ring
        rw [h4]
        linarith

theorem addRow_length (d a : ℤ) (w r : List ℤ) (h : w.length = r.length) :
    (addRow d a w r).length = r.length := by
  induction w generalizing r with
  | nil => cases r <;> simp_all [addRow]
  | cons b w ih =>
    cases r with
    | nil => simp at h
    | cons x r => simp [addRow, ih r (by simpa using h)]

theorem update_length (d : ℤ) (w : List ℤ) (R : Tri) (h : w.length = R.length) :
    (update d w R).length = R.length := by
  induction w generalizing R with
  | nil => cases R <;> simp_all [update]
  | cons b w ih =>
    cases R with
    | nil => simp at h
    | cons x r => simp [update, ih r (by simpa using h)]

theorem update_shape (d : ℤ) (w : List ℤ) (R : Tri) (h : w.length = R.length)
    (hR : shape R = true) : shape (update d w R) = true := by
  induction w generalizing R with
  | nil => cases R <;> simp_all [update]
  | cons b w ih =>
    cases R with
    | nil => simp at h
    | cons r R =>
      have h1 : w.length = R.length := by simpa using h
      simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hR
      simp only [update, shape, Bool.and_eq_true, decide_eq_true_eq, ih R h1 hR.2, and_true,
        update_length d w R h1]
      split_ifs
      · exact hR.1
      · rw [addRow_length d b w r (by omega), hR.1]

theorem form_update {d : ℤ} (hd : 0 < d) (w : List ℤ) (R : Tri) (v : List ℝ)
    (h : w.length = R.length) (hR : shape R = true) (hv : v.length = R.length) :
    form (update d w R) v ≤ form R v + pairs w v / d := by
  induction w generalizing R v with
  | nil =>
    cases R with
    | nil => cases v <;> simp [update, form, pairs]
    | cons _ _ => simp at h
  | cons a w ih =>
    cases R with
    | nil => simp at h
    | cons r R =>
      cases v with
      | nil => simp at hv
      | cons y v =>
        have h1 : w.length = R.length := by simpa using h
        have h2 : v.length = R.length := by simpa using hv
        simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hR
        have h3 := ih R v h1 hR.2 h2
        have h4 : star (if a = 0 then r else addRow d a w r) y v
            ≤ star r y v + a * star w y v / d := by
          split_ifs with h0
          · simp [h0]
          · exact star_addRow hd w r y v (by omega) (by omega)
        simp only [update, form, pairs, add_div]
        linarith

theorem star_zero (w : List ℤ) (x : ℝ) (v : List ℝ) (h : w.all (· = 0) = true) :
    star w x v = 0 := by
  induction w generalizing v with
  | nil => simp [star]
  | cons a w ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases v with
    | nil => simp [star]
    | cons y v => simp [star, h.1, ih v h.2]

theorem elim_sound (n : ℕ) (R : Tri) (v : List ℝ) (hs : shape R = true)
    (hv : v.length = R.length) (h : elim n R = true) : 0 ≤ form R v := by
  induction n generalizing R v with
  | zero =>
    cases R with
    | nil => simp [form]
    | cons _ _ => simp [elim] at h
  | succ n ih =>
    cases R with
    | nil => simp [form]
    | cons w R =>
      cases v with
      | nil => simp at hv
      | cons x v =>
        have hv' : v.length = R.length := by simpa using hv
        simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hs
        simp only [elim] at h
        simp only [form]
        split_ifs at h with h0
        · rw [star_zero w x v h0, zero_add]
          exact ih R v hs.2 hv' h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hd, h⟩ := h
          have hd' : (0 : ℝ) < (w.sum : ℤ) := by exact_mod_cast hd
          have h1 := ih (update w.sum w R) v (update_shape _ w R hs.1 hs.2)
            (by rw [update_length _ w R hs.1, hv']) h
          have h2 := form_update hd w R v hs.1 hs.2 hv'
          have h3 := complete_square w x v (by omega)
          have h4 : pairs w v / (w.sum : ℤ) ≤ star w x v := by
            rw [div_le_iff₀ hd']
            nlinarith [sq_nonneg (lin w x v)]
          linarith

/-- **Soundness**: a passing check proves the signed Laplacian positive semidefinite. -/
theorem check_sound (R : Tri) (h : check R = true) (v : List ℝ) (hv : v.length = R.length) :
    0 ≤ form R v := by
  simp only [check, Bool.and_eq_true] at h
  exact elim_sound _ R v h.1 hv h.2

end Laplacian
