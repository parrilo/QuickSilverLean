import Mathlib

/-!
# Sparse checks with exact arithmetic

Normal forms of linear combinations, and nonnegativity of a signed weighted graph form
`∑ w (u a - u b)²` by eliminating vertices with positive pivots, rounding weights down.
No order or shape of the input is assumed: a malformed input makes a check fail.
-/

open Finset

namespace Sparse

/-! ### Linear combinations -/

/-- Value of a list of keyed coefficients. -/
def ev (φ : ℕ → ℝ) (L : List (ℕ × ℚ)) : ℝ := (L.map fun p => (p.2 : ℝ) * φ p.1).sum

@[simp] theorem ev_nil (φ) : ev φ [] = 0 := rfl
@[simp] theorem ev_cons (φ p L) : ev φ (p :: L) = (p.2 : ℝ) * φ p.1 + ev φ L := by simp [ev]
@[simp] theorem ev_append (φ L M) : ev φ (L ++ M) = ev φ L + ev φ M := by simp [ev]

theorem ev_flatMap {α : Type*} (φ) (l : List α) (g : α → List (ℕ × ℚ)) :
    ev φ (l.flatMap g) = (l.map fun a => ev φ (g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Merge equal neighbouring keys, dropping zeros. -/
def comb (k : ℕ) (c : ℚ) : List (ℕ × ℚ) → List (ℕ × ℚ) → List (ℕ × ℚ)
  | [], acc => if c = 0 then acc else (k, c) :: acc
  | (k', c') :: l, acc =>
      if k' = k then comb k (c + c') l acc
      else comb k' c' l (if c = 0 then acc else (k, c) :: acc)

theorem ev_comb (φ) (l : List (ℕ × ℚ)) (k c acc) :
    ev φ (comb k c l acc) = (c : ℝ) * φ k + ev φ l + ev φ acc := by
  induction l generalizing k c acc with
  | nil => unfold comb; split_ifs with h <;> simp [h]
  | cons p l ih =>
    obtain ⟨k', c'⟩ := p
    unfold comb
    split_ifs with h1 h2
    · subst h1; rw [ih, ev_cons]; push_cast; ring
    · rw [ih, ev_cons, h2]; push_cast; ring
    · rw [ih, ev_cons, ev_cons]; ring

def norm (L : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  match L.mergeSort (fun a b => decide (a.1 ≤ b.1)) with
  | [] => []
  | (k, c) :: l => comb k c l []

theorem ev_norm (φ) (L : List (ℕ × ℚ)) : ev φ (norm L) = ev φ L := by
  have h : ev φ (L.mergeSort fun a b => decide (a.1 ≤ b.1)) = ev φ L :=
    ((List.mergeSort_perm L _).map _).sum_eq
  rw [← h, norm]
  split
  · next e => rw [e]
  · next k c l e => rw [e, ev_comb, ev_cons, ev_nil, add_zero]

def vanish (L : List (ℕ × ℚ)) : Bool := (norm L).isEmpty

theorem vanish_sound {L : List (ℕ × ℚ)} (h : vanish L = true) (φ) : ev φ L = 0 := by
  rw [← ev_norm, List.isEmpty_iff.1 h, ev_nil]

/-! ### Elimination -/

abbrev Row := List (ℕ × ℤ)

/-- `∑ w (x - u b)²` over a row. -/
def rf (u : ℕ → ℝ) (x : ℝ) (r : Row) : ℝ := (r.map fun p => (p.2 : ℝ) * (x - u p.1) ^ 2).sum

@[simp] theorem rf_nil (u x) : rf u x [] = 0 := rfl
@[simp] theorem rf_cons (u x p r) : rf u x (p :: r) = (p.2 : ℝ) * (x - u p.1) ^ 2 + rf u x r := by
  simp [rf]

/-- Sum of the rows of the vertices `i, i + 1, …`. -/
def form (u : ℕ → ℝ) : ℕ → List Row → ℝ
  | _, [] => 0
  | i, r :: rs => rf u (u i) r + form u (i + 1) rs

/-- Sum of two rows. -/
def merge : Row → Row → Row
  | [], s => s
  | r, [] => r
  | (a, v) :: r, (b, w) :: s =>
      if a < b then (a, v) :: merge r ((b, w) :: s)
      else if b < a then (b, w) :: merge ((a, v) :: r) s
      else (a, v + w) :: merge r s
termination_by r s => r.length + s.length

theorem rf_merge (u x) (r s : Row) : rf u x (merge r s) = rf u x r + rf u x s := by
  induction r, s using merge.induct with
  | case1 s => simp [merge]
  | case2 r h => cases r <;> simp [merge]
  | case3 a v r b w s h ih => rw [merge, ite_eq_left h, rf_cons, ih]; simp only [rf_cons]; ring
  | case4 a v r b w s h h' ih =>
    rw [merge, ite_eq_right h, ite_eq_left h', rf_cons, ih]; simp only [rf_cons]; ring
  | case5 a v r b w s h h' ih =>
    have : a = b := by omega
    subst this
    rw [merge, ite_eq_right h, ite_eq_right h', rf_cons, ih]; simp only [rf_cons]; push_cast; ring

/-- Weights of the new edges at one neighbour, rounded down. -/
def fan (p w : ℤ) (r : Row) : Row := r.map fun q => (q.1, w * q.2 / p)

/-- `∑_{b before c} w_b w_c (u b - u c)²`. -/
def pairs (u : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | (b, w) :: r => (w : ℝ) * rf u (u b) r + pairs u r

theorem rf_fan {p : ℤ} (hp : 0 < p) (u x w) (r : Row) :
    (p : ℝ) * rf u x (fan p w r) ≤ (w : ℝ) * rf u x r := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  induction r with
  | nil => simp [fan]
  | cons q r ih =>
    have h : ((p * (w * q.2 / p) : ℤ) : ℝ) ≤ ((w * q.2 : ℤ) : ℝ) := by
      exact_mod_cast Int.mul_ediv_self_le hp.ne'
    push_cast at h
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (x - u q.1))
    simp only [fan, List.map_cons, rf_cons] at ih ⊢
    linarith

/-- Add the new edges to the rows of the vertices `j, j + 1, …`. -/
def fill (p : ℤ) : ℕ → Row → List Row → Option (List Row)
  | _, [], qs => some qs
  | _, [_], qs => some qs
  | _, _ :: _ :: _, [] => none
  | j, (b, w) :: c :: r, q :: qs =>
      if b = j then (fill p (j + 1) (c :: r) qs).map (merge q (fan p w (c :: r)) :: ·)
      else (fill p (j + 1) ((b, w) :: c :: r) qs).map (q :: ·)

theorem fill_sound {p : ℤ} (hp : 0 < p) (u) (qs : List Row) :
    ∀ (j : ℕ) (r : Row) (qs' : List Row), fill p j r qs = some qs' →
      qs'.length = qs.length ∧ (p : ℝ) * form u j qs' ≤ p * form u j qs + pairs u r := by
  induction qs with
  | nil =>
    intro j r qs' h
    match r with
    | [] => simp only [fill, Option.some.injEq] at h; subst h; simp [pairs]
    | [_] => simp only [fill, Option.some.injEq] at h; subst h; simp [pairs]
    | _ :: _ :: _ => simp [fill] at h
  | cons q qs ih =>
    intro j r qs' h
    match r with
    | [] => simp only [fill, Option.some.injEq] at h; subst h; simp [pairs]
    | [_] => simp only [fill, Option.some.injEq] at h; subst h; simp [pairs]
    | (b, w) :: c :: r =>
      simp only [fill] at h
      split_ifs at h with hb
      · obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨l, i⟩ := ih _ _ _ h1
        subst hb
        have := rf_fan hp u (u b) w (c :: r)
        refine ⟨by simp [l], ?_⟩
        rw [pairs, form, form, rf_merge]
        linarith
      · obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨l, i⟩ := ih _ _ _ h1
        refine ⟨by simp [l], ?_⟩
        rw [form, form]
        linarith

def total (r : Row) : ℤ := (r.map Prod.snd).sum

/-- Lagrange's identity gives the value after minimizing over the eliminated vertex. -/
theorem pairs_le (u x) (r : Row) : pairs u r ≤ (total r : ℝ) * rf u x r := by
  have key : ∀ r : Row, (total r : ℝ) * rf u x r
      = pairs u r + (r.map fun p => (p.2 : ℝ) * (x - u p.1)).sum ^ 2 := by
    intro r
    have aux : ∀ (y : ℝ) (r : Row), rf u y r = rf u x r
        - 2 * (x - y) * (r.map fun p => (p.2 : ℝ) * (x - u p.1)).sum
        + (x - y) ^ 2 * (total r : ℝ) := by
      intro y r
      induction r with
      | nil => simp [total]
      | cons q r ih =>
        simp only [rf_cons, ih, total, List.map_cons, List.sum_cons]; push_cast; ring
    induction r with
    | nil => simp [total, pairs]
    | cons q r ih =>
      obtain ⟨b, w⟩ := q
      rw [pairs, aux (u b) r]
      have : (total ((b, w) :: r) : ℝ) = w + total r := by simp [total]
      rw [this, rf_cons, List.map_cons, List.sum_cons]
      linear_combination ih
  rw [key]
  linarith [sq_nonneg (r.map fun p => (p.2 : ℝ) * (x - u p.1)).sum]

/-- Eliminate all vertices. -/
def elim : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n + 1, i, r :: rs => match r with
    | [] => elim n (i + 1) rs
    | _ => decide (0 < total r) && match fill (total r) (i + 1) r rs with
      | none => false
      | some rs' => elim n (i + 1) rs'

theorem elim_sound (u) (n : ℕ) : ∀ i rows, elim n i rows = true → 0 ≤ form u i rows := by
  induction n with
  | zero => intro i rows h; cases rows <;> simp [elim, form] at h ⊢
  | succ n ih =>
    intro i rows h
    match rows with
    | [] => simp [form]
    | [] :: rs => simp only [elim] at h; simpa [form] using ih _ _ h
    | (a :: r) :: rs =>
      simp only [elim, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hp, h⟩ := h
      split at h
      · simp at h
      · next rs' e =>
        obtain ⟨-, h2⟩ := fill_sound hp u rs _ _ _ e
        have h3 := pairs_le u (u i) (a :: r)
        have hp' : (0 : ℝ) < total (a :: r) := by exact_mod_cast hp
        have h4 := mul_nonneg hp'.le (ih _ _ h)
        rw [form]
        refine le_of_mul_le_mul_left ?_ hp'
        linarith

/-- Eliminate all vertices but the last, which must then be connected to `g` only. -/
def last (g : ℕ) : ℕ → ℕ → List Row → Option ℤ
  | _, _, [] => none
  | 0, _, _ => none
  | _ + 1, _, [r] => if r.all fun p => p.1 = g then some (total r) else none
  | n + 1, i, r :: s :: rs => match r with
    | [] => last g n (i + 1) (s :: rs)
    | _ => if 0 < total r then match fill (total r) (i + 1) r (s :: rs) with
      | none => none
      | some rs' => last g n (i + 1) rs'
      else none

theorem last_sound (u) (g : ℕ) (hg : u g = 0) (n : ℕ) : ∀ i rows k, last g n i rows = some k →
    (k : ℝ) * u (i + rows.length - 1) ^ 2 ≤ form u i rows := by
  induction n with
  | zero => intro i rows k h; cases rows <;> simp [last] at h
  | succ n ih =>
    intro i rows k h
    match rows with
    | [] => simp [last] at h
    | [r] =>
      simp only [last] at h
      split_ifs at h with h1
      simp only [Option.some.injEq] at h
      subst h
      have : ∀ r : Row, (∀ p ∈ r, p.1 = g) → rf u (u i) r = (total r : ℝ) * u i ^ 2 := by
        intro r hr
        induction r with
        | nil => simp [total]
        | cons q r ih =>
          rw [rf_cons, ih fun p hp => hr p (by simp [hp]), hr q (by simp), hg]
          simp only [total, List.map_cons, List.sum_cons]; push_cast; ring
      rw [form, form, this r (by simpa using h1)]
      simp
    | [] :: s :: rs =>
      simp only [last] at h
      have := ih _ _ _ h
      simp only [form, rf_nil, zero_add, List.length_cons] at this ⊢
      convert this using 4; omega
    | (a :: r) :: s :: rs =>
      simp only [last] at h
      split_ifs at h with hp
      split at h
      · simp at h
      · next rs' e =>
        obtain ⟨l, h2⟩ := fill_sound hp u (s :: rs) _ _ _ e
        have h3 := pairs_le u (u i) (a :: r)
        have hp' : (0 : ℝ) < total (a :: r) := by exact_mod_cast hp
        have h4 := mul_le_mul_of_nonneg_left (ih _ _ _ h) hp'.le
        have e2 : i + 1 + rs'.length - 1 = i + ((a :: r) :: s :: rs).length - 1 := by
          rw [l]; simp only [List.length_cons]; omega
        rw [e2] at h4
        rw [form]
        refine le_of_mul_le_mul_left ?_ hp'
        linarith

/-! ### Relabelling -/

/-- An edge list, summed. -/
def edges (u : ℕ → ℝ) (E : List (ℕ × ℕ × ℤ)) : ℝ :=
  (E.map fun e => (e.2.2 : ℝ) * (u e.1 - u e.2.1) ^ 2).sum

/-- Adjacency lists, both directions. -/
def adjacency (m : ℕ) (E : List (ℕ × ℕ × ℤ)) : Array Row :=
  E.foldl (fun A e => (A.modify e.1 ((e.2.1, e.2.2) :: ·)).modify e.2.1 ((e.1, e.2.2) :: ·))
    (Array.replicate m [])

def nb (A : Array Row) (a : ℕ) : Row := A.getD a []

/-- Sum of a function of directed edges. -/
def dsum (A : Array Row) (φ : ℕ → ℕ → ℤ → ℝ) : ℝ :=
  ∑ a ∈ range A.size, ((nb A a).map fun p => φ a p.1 p.2).sum

theorem dsum_modify (A : Array Row) (φ) (i : ℕ) (x : ℕ × ℤ) :
    dsum (A.modify i (x :: ·)) φ = dsum A φ + if i < A.size then φ i x.1 x.2 else 0 := by
  have h : ∀ a ∈ range A.size, ((nb (A.modify i (x :: ·)) a).map fun p => φ a p.1 p.2).sum
      = ((nb A a).map fun p => φ a p.1 p.2).sum + if a = i then φ i x.1 x.2 else 0 := by
    intro a ha
    have ha := mem_range.1 ha
    simp only [nb, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases h : i = a
    · subst h
      simp [ha, add_comm]
    · simp [h, Ne.symm h]
  rw [dsum, Array.size_modify, sum_congr rfl h, sum_add_distrib, dsum]
  congr 1
  simp [sum_ite_eq']

theorem dsum_adjacency (m : ℕ) (E : List (ℕ × ℕ × ℤ)) (φ) : (adjacency m E).size = m ∧
    dsum (adjacency m E) φ = (E.map fun e => (if e.1 < m then φ e.1 e.2.1 e.2.2 else 0)
      + if e.2.1 < m then φ e.2.1 e.1 e.2.2 else 0).sum := by
  have key : ∀ (E : List (ℕ × ℕ × ℤ)) (A : Array Row), A.size = m →
      (E.foldl (fun A e => (A.modify e.1 ((e.2.1, e.2.2) :: ·)).modify e.2.1
        ((e.1, e.2.2) :: ·)) A).size = m ∧
      dsum (E.foldl (fun A e => (A.modify e.1 ((e.2.1, e.2.2) :: ·)).modify e.2.1
        ((e.1, e.2.2) :: ·)) A) φ = dsum A φ
        + (E.map fun e => (if e.1 < m then φ e.1 e.2.1 e.2.2 else 0)
          + if e.2.1 < m then φ e.2.1 e.1 e.2.2 else 0).sum := by
    intro E
    induction E with
    | nil => intro A hA; simp [hA]
    | cons e E ih =>
      intro A hA
      obtain ⟨h1, h2⟩ := ih ((A.modify e.1 ((e.2.1, e.2.2) :: ·)).modify e.2.1 ((e.1, e.2.2) :: ·))
        (by simp [hA])
      refine ⟨by simpa using h1, ?_⟩
      rw [List.foldl_cons, h2, dsum_modify, dsum_modify, Array.size_modify, hA, List.map_cons,
        List.sum_cons]
      ring
  obtain ⟨h1, h2⟩ := key E (Array.replicate m []) (by simp)
  refine ⟨h1, ?_⟩
  rw [adjacency, h2]
  have : dsum (Array.replicate m []) φ = 0 := by
    refine sum_eq_zero fun a ha => ?_
    simp only [nb, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> simp
  rw [this, zero_add]

/-- Positions of the listed vertices; all others get the length of the list. -/
def posOf (m : ℕ) (ord : Array ℕ) : Array ℕ :=
  (List.range ord.size).foldl (fun P i => P.setIfInBounds (ord.getD i 0) i)
    (Array.replicate m ord.size)

/-- `P` and `ord` are inverse to each other on the listed vertices. -/
def posOk (m : ℕ) (ord P : Array ℕ) : Bool :=
  (List.range ord.size).all (fun i => decide (ord.getD i 0 < m ∧ P.getD (ord.getD i 0) 0 = i)) &&
  (List.range m).all fun a =>
    decide (P.getD a 0 = ord.size ∨ (P.getD a 0 < ord.size ∧ ord.getD (P.getD a 0) 0 = a))

def place (m : ℕ) (P : Array ℕ) (k a : ℕ) : ℕ := if a < m then P.getD a 0 else k

/-- Combine parallel edges of a sorted row. -/
def comb1 : Row → Row
  | [] => []
  | p :: r => merge [p] (comb1 r)

theorem rf_comb1 (u x) (r : Row) : rf u x (comb1 r) = rf u x r := by
  induction r with
  | nil => rfl
  | cons p r ih => rw [comb1, rf_merge, ih]; simp

/-- Rows after relabelling, each edge at its earlier end. -/
def rowsOf (m : ℕ) (A : Array Row) (ord P : Array ℕ) : List Row :=
  (List.range ord.size).map fun i =>
    comb1 (((nb A (ord.getD i 0)).filterMap fun p =>
      let b := place m P ord.size p.1
      if i < b then some (b, p.2) else none).mergeSort fun a b => decide (a.1 ≤ b.1))

theorem rf_filterMap (u : ℕ → ℝ) (x : ℝ) (pl : ℕ → ℕ) (i : ℕ) (r : Row) :
    rf u x (r.filterMap fun p => if i < pl p.1 then some (pl p.1, p.2) else none)
      = (r.map fun p => if i < pl p.1 then (p.2 : ℝ) * (x - u (pl p.1)) ^ 2 else 0).sum := by
  induction r with
  | nil => simp
  | cons q r ih =>
    rw [List.filterMap_cons]
    split_ifs with h
    · simp [ih, h]
    · simp [ih, h]

theorem form_map (u : ℕ → ℝ) (g : ℕ → Row) (n : ℕ) :
    form u 0 ((List.range n).map g) = ∑ i ∈ range n, rf u (u i) (g i) := by
  have key : ∀ (n j : ℕ), form u j ((List.range' j n).map g)
      = ∑ i ∈ range n, rf u (u (j + i)) (g (j + i)) := by
    intro n
    induction n with
    | zero => intro j; simp [form]
    | succ n ih =>
      intro j
      rw [List.range'_succ, List.map_cons, form, ih, sum_range_succ', add_comm]
      simp only [add_zero, add_assoc, add_comm 1]
  have := key n 0
  simpa [List.range_eq_range'] using this

/-- Relabelling a graph form when all vertices that are not listed have value zero. -/
theorem relabel {m : ℕ} {E : List (ℕ × ℕ × ℤ)} {ord P : Array ℕ} (hP : posOk m ord P = true)
    (u : ℕ → ℝ) (h0 : ∀ a, (a < m → P.getD a 0 = ord.size) → u a = 0)
    (hd : E.all (fun e => decide (e.1 ≠ e.2.1)) = true) :
    form (fun i => if i < ord.size then u (ord.getD i 0) else 0) 0
      (rowsOf m (adjacency m E) ord P) = edges u E := by
  classical
  simp only [posOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hP
  obtain ⟨p1, p2⟩ := hP
  set k := ord.size with hk
  set A := adjacency m E with hA
  set pl := place m P k with hpl
  set u' : ℕ → ℝ := fun i => if i < k then u (ord.getD i 0) else 0 with hu'
  have hup : ∀ a, u' (pl a) = u a := by
    intro a
    by_cases ha : a < m
    · have e : pl a = P.getD a 0 := by simp [hpl, place, ha]
      rcases p2 a ha with h | ⟨h, h'⟩
      · rw [e, h, h0 a fun _ => h]; simp [hu']
      · rw [e]; simp only [hu', h, ite_true, h']
    · have e : pl a = k := by simp [hpl, place, ha]
      rw [e, h0 a fun h => absurd h ha]; simp [hu']
  have hple : ∀ a, pl a ≤ k := by
    intro a
    by_cases ha : a < m
    · have e : pl a = P.getD a 0 := by simp [hpl, place, ha]
      rcases p2 a ha with h | ⟨h, _⟩ <;> omega
    · have e : pl a = k := by simp [hpl, place, ha]
      omega
  have hinj : ∀ a b, pl a = pl b → a = b ∨ (u a = 0 ∧ u b = 0) := by
    intro a b h
    rcases (hple a).lt_or_eq with h1 | h1
    · left
      have g : ∀ a, pl a < k → ord.getD (pl a) 0 = a := by
        intro a h1
        by_cases ha : a < m
        · have e : pl a = P.getD a 0 := by simp [hpl, place, ha]
          rcases p2 a ha with h | ⟨_, h'⟩
          · omega
          · rw [e]; exact h'
        · have e : pl a = k := by simp [hpl, place, ha]
          omega
      rw [← g a h1, h, g b (h ▸ h1)]
    · right
      rw [← hup a, ← hup b, ← h, h1]; simp [hu']
  -- directed edges from the earlier end
  set φ : ℕ → ℕ → ℤ → ℝ := fun a b w => if pl a < pl b then (w : ℝ) * (u a - u b) ^ 2 else 0 with hφ
  have s1 : form u' 0 (rowsOf m A ord P)
      = ∑ i ∈ range k, ((nb A (ord.getD i 0)).map fun p => φ (ord.getD i 0) p.1 p.2).sum := by
    rw [rowsOf, form_map]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have e : pl (ord.getD i 0) = i := by
      simp only [hpl, place]; rw [ite_eq_left (p1 i hi).1, (p1 i hi).2]
    have pm : ∀ r : Row, rf u' (u' i) (r.mergeSort fun a b => decide (a.1 ≤ b.1)) = rf u' (u' i) r :=
      fun r => ((List.mergeSort_perm r _).map _).sum_eq
    rw [rf_comb1, pm]
    have := rf_filterMap u' (u' i) pl i (nb A (ord.getD i 0))
    simp only [hφ, e]
    rw [show (nb A (ord.getD i 0)).filterMap (fun p => let b := place m P ord.size p.1
      if i < b then some (b, p.2) else none) = (nb A (ord.getD i 0)).filterMap fun p =>
        if i < pl p.1 then some (pl p.1, p.2) else none from rfl, this]
    have ei : u' i = u (ord.getD i 0) := by simp only [hu', hi, ite_true]
    simp only [hup, ei]
  obtain ⟨a1, a2⟩ := dsum_adjacency m E φ
  have s2 : dsum A φ
      = ∑ i ∈ range k, ((nb A (ord.getD i 0)).map fun p => φ (ord.getD i 0) p.1 p.2).sum := by
    rw [dsum, a1]
    symm
    have inj : Set.InjOn (fun i => ord.getD i 0) (range k : Set ℕ) := by
      intro i hi j hj h
      have hi := (p1 i (by simpa using hi)).2
      have hj := (p1 j (by simpa using hj)).2
      simp only at h
      rw [← hi, h, hj]
    rw [← sum_image (f := fun a => ((nb A a).map fun p => φ a p.1 p.2).sum) inj]
    refine sum_subset (fun a ha => ?_) fun a ha hna => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      exact mem_range.2 (p1 i (mem_range.1 hi)).1
    · have ha := mem_range.1 ha
      have e : pl a = P.getD a 0 := by simp [hpl, place, ha]
      have : pl a = k := by
        rcases p2 a ha with h | ⟨h, h'⟩
        · omega
        · exact absurd (mem_image.2 ⟨_, mem_range.2 h, h'⟩) hna
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      simp only [hφ, this]
      rw [ite_eq_right]; have := hple p.1; omega
  rw [s1, ← s2, a2, edges]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hne : e.1 ≠ e.2.1 := by
    have := List.all_eq_true.1 hd e he; simpa using this
  have out : ∀ a, ¬ a < m → pl a = k := fun a ha => by simp [hpl, place, ha]
  have g1 : (if e.1 < m then φ e.1 e.2.1 e.2.2 else 0) = φ e.1 e.2.1 e.2.2 := by
    split_ifs with h
    · rfl
    · simp only [hφ, out _ h]; rw [ite_eq_right]; have := hple e.2.1; omega
  have g2 : (if e.2.1 < m then φ e.2.1 e.1 e.2.2 else 0) = φ e.2.1 e.1 e.2.2 := by
    split_ifs with h
    · rfl
    · simp only [hφ, out _ h]; rw [ite_eq_right]; have := hple e.1; omega
  rw [g1, g2]
  simp only [hφ]
  rcases lt_trichotomy (pl e.1) (pl e.2.1) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]; ring
  · rcases hinj _ _ h with h' | ⟨h1, h2⟩
    · exact absurd h' hne
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), h1, h2]; ring
  · rw [ite_eq_right (by omega), ite_eq_left h]; ring

/-! ### From a quadratic polynomial to a graph -/

/-- Monomials `u a u b` are keyed by `a K + b`. -/
def mono (K : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ := u (k / K) * u (k % K)

/-- Edge weights in units of `1 / U`, rounded down. -/
def mkEdges (K : ℕ) (U : ℕ) (L : List (ℕ × ℚ)) : List (ℕ × ℕ × ℤ) :=
  L.filterMap fun p => if p.1 / K = p.1 % K then none
    else some (p.1 / K, p.1 % K, ⌊(-p.2 / 2 * U : ℚ)⌋)

/-- Row sums. -/
def diags (K : ℕ) (L : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  L.flatMap fun p => if p.1 / K = p.1 % K then [(p.1 / K, p.2)]
    else [(p.1 / K, p.2 / 2), (p.1 % K, p.2 / 2)]

/-- Edges to the ground `g`. -/
def mkGround (g U : ℕ) (L : List (ℕ × ℚ)) : List (ℕ × ℕ × ℤ) :=
  L.map fun p => (p.1, g, ⌊(p.2 * U : ℚ)⌋)

/-- The graph of a polynomial. -/
def graph (K g U : ℕ) (L : List (ℕ × ℚ)) : List (ℕ × ℕ × ℤ) :=
  let M := norm L
  mkGround g U (norm (diags K M)) ++ mkEdges K U M

theorem graph_le {K g U : ℕ} (L : List (ℕ × ℚ)) (u : ℕ → ℝ) (hg : u g = 0) :
    edges u (graph K g U L) ≤ U * ev (mono K u) L := by
  have fl : ∀ x : ℚ, ((⌊x⌋ : ℤ) : ℝ) ≤ (x : ℝ) := fun x => by exact_mod_cast Int.floor_le x
  rw [← ev_norm (mono K u) L, graph]
  simp only [edges, List.map_append, List.sum_append]
  generalize norm L = M
  have h1 : ((mkGround g U (norm (diags K M))).map fun e => (e.2.2 : ℝ) * (u e.1 - u e.2.1) ^ 2).sum
      ≤ U * ev (fun a => u a ^ 2) (diags K M) := by
    rw [← ev_norm]
    generalize norm (diags K M) = R
    induction R with
    | nil => simp [mkGround]
    | cons p R ih =>
      have := mul_le_mul_of_nonneg_right (fl (p.2 * U)) (sq_nonneg (u p.1))
      simp only [mkGround, List.map_cons, List.sum_cons, ev_cons, hg, sub_zero] at ih ⊢
      push_cast at this
      linarith
  have h2 : ((mkEdges K U M).map fun e => (e.2.2 : ℝ) * (u e.1 - u e.2.1) ^ 2).sum
      ≤ U * (ev (mono K u) M - ev (fun a => u a ^ 2) (diags K M)) := by
    clear h1
    induction M with
    | nil => simp [mkEdges, diags]
    | cons p M ih =>
      by_cases h : p.1 / K = p.1 % K
      · simp only [mkEdges, diags, List.filterMap_cons, h, ite_true, List.flatMap_cons, ev_append,
          ev_cons, ev_nil, mono] at ih ⊢
        linarith
      · have := mul_le_mul_of_nonneg_right (fl (-p.2 / 2 * U))
          (sq_nonneg (u (p.1 / K) - u (p.1 % K)))
        simp only [mkEdges, diags, List.filterMap_cons, h, ite_false, List.flatMap_cons, ev_append,
          ev_cons, ev_nil, mono, List.map_cons, List.sum_cons] at ih ⊢
        push_cast at this ⊢
        linarith
  linarith

theorem graph_ne {K g U : ℕ} {L : List (ℕ × ℚ)}
    (h : (norm (diags K (norm L))).all (fun p => decide (p.1 ≠ g)) = true) :
    (graph K g U L).all (fun e => decide (e.1 ≠ e.2.1)) = true := by
  rw [graph, List.all_append, Bool.and_eq_true]
  constructor
  · rw [mkGround, List.all_map]; exact h
  · rw [List.all_eq_true]
    intro e he
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.1 he
    split_ifs at hp with h1
    simp only [Option.some.injEq] at hp
    subst hp
    simpa using h1

/-- Nonnegativity of a polynomial, given an elimination order of its variables `< g`. -/
def psd (K g U : ℕ) (ord : Array ℕ) (L : List (ℕ × ℚ)) : Bool :=
  let E := graph K g U L
  let P := posOf g ord
  decide (0 < U) && decide (ord.size = g) && posOk g ord P
    && E.all (fun e => decide (e.1 ≠ e.2.1)) && elim g 0 (rowsOf g (adjacency g E) ord P)

theorem psd_sound {K g U : ℕ} {ord : Array ℕ} {L : List (ℕ × ℚ)} (h : psd K g U ord L = true)
    (u : ℕ → ℝ) (hu : ∀ a, g ≤ a → u a = 0) : 0 ≤ ev (mono K u) L := by
  simp only [psd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hU : (0 : ℝ) < U := by exact_mod_cast h1
  have r := relabel h3 u (fun a ha => by
    by_cases hag : a < g
    · exfalso
      have h3' := h3
      simp only [posOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at h3'
      -- all vertices are listed, so none is mapped to the end
      have inj : Set.InjOn (fun i => ord.getD i 0) (range ord.size : Set ℕ) := by
        intro i hi j hj h
        have hi := (h3'.1 i (by simpa using hi)).2
        have hj := (h3'.1 j (by simpa using hj)).2
        simp only at h
        rw [← hi, h, hj]
      have hs : (range ord.size).image (fun i => ord.getD i 0) = range g := by
        refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          exact mem_range.2 (h3'.1 i (mem_range.1 hi)).1
        · rw [card_image_of_injOn inj, card_range, card_range, h2]
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hs ▸ mem_range.2 hag)
      have := (h3'.1 i (mem_range.1 hi)).2
      have e := ha hag
      have := mem_range.1 hi
      omega
    · exact hu a (by omega)) h4
  have := elim_sound (fun i => if i < ord.size then u (ord.getD i 0) else 0) g 0 _ h5
  rw [r] at this
  refine le_of_mul_le_mul_left ?_ hU
  linarith [graph_le (K := K) (U := U) L u (hu g le_rfl)]

/-- The same graph with all vertices outside `ord` at zero, minimized over all but the last. -/
def pinned (g : ℕ) (A : Array Row) (ord P : Array ℕ) : Option ℤ :=
  last ord.size ord.size 0 (rowsOf g A ord P)

theorem pinned_sound {K g U : ℕ} (_hU : 0 < U) {ord P : Array ℕ} {L : List (ℕ × ℚ)} {k : ℤ}
    (hP : posOk g ord P = true) (h0 : 0 < ord.size)
    (hE : (graph K g U L).all (fun e => decide (e.1 ≠ e.2.1)) = true)
    (h : pinned g (adjacency g (graph K g U L)) ord P = some k) (u : ℕ → ℝ)
    (hu : ∀ a, (a < g → P.getD a 0 = ord.size) → u a = 0) :
    (k : ℝ) * u (ord.getD (ord.size - 1) 0) ^ 2 ≤ U * ev (mono K u) L := by
  have r := relabel hP u hu hE
  have h1 := last_sound (fun i => if i < ord.size then u (ord.getD i 0) else 0) ord.size
    (by simp) _ _ _ _ h
  rw [r] at h1
  have e : 0 + (rowsOf g (adjacency g (graph K g U L)) ord P).length - 1 = ord.size - 1 := by
    simp [rowsOf]
  rw [e] at h1
  simp only [Nat.sub_lt h0 one_pos, ite_true] at h1
  exact h1.trans (graph_le L u (hu g fun h => absurd h (lt_irrefl _)))

end Sparse
