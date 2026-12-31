import LeanCertificates.Upper.Check

/-!
# Geometry, balance and transfer checks

`geoOk` and `balOk` concern one tree, `endOk` one tree with the labels of one action.
Two endpoints of an interpolating rule are combined with `Mult.mix`.
-/

open scoped RealInnerProductSpace
open Finset Sparse

namespace Rec

theorem rc0 {q : ℚ} (h : 0 ≤ q) : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.2 h

/-! ### Geometry and balance -/

def geoOk (G : GQ) : Bool :=
  decide (0 < G.n) && decide (G.w 0 = 1)
  && (List.range G.n).all fun k => decide ((k = 0 ∨ G.par k < k) ∧ 0 ≤ G.a k ∧ 0 ≤ G.b k ∧ 0 ≤ G.h k
      ∧ 0 ≤ G.w k ∧ 0 ≤ G.q k ∧ 0 ≤ G.r k ∧ 0 ≤ G.H k ∧ 0 ≤ G.L k)

/-- The geometry with prescribed real gradient coefficients. -/
def GQ.wl (G : GQ) (l : ℕ → ℝ) : Geo := { G.geo with l := l }

theorem geo_ok {G : GQ} (h : geoOk G = true) (l : ℕ → ℝ) : (G.wl l).Ok := by
  simp only [geoOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h0, h1⟩, h⟩ := h
  exact ⟨h0, fun k k1 k2 => (h k k2).1.resolve_left (by omega), fun k hk => rc0 (h k hk).2.1,
    fun k hk => rc0 (h k hk).2.2.1, fun k hk => rc0 (h k hk).2.2.2.1,
    fun k hk => rc0 (h k hk).2.2.2.2.1, fun k hk => rc0 (h k hk).2.2.2.2.2.1,
    fun k hk => rc0 (h k hk).2.2.2.2.2.2.1, fun k hk => rc0 (h k hk).2.2.2.2.2.2.2.1,
    fun k hk => rc0 (h k hk).2.2.2.2.2.2.2.2, by
      show ((G.w 0 : ℚ) : ℝ) = 1; rw [h1]; norm_num⟩

/-- Sum over `range n`. -/
def rsum (n : ℕ) (f : ℕ → ℚ) : ℚ := (List.range n).foldl (fun s i => s + f i) 0

theorem rsum_eq (n : ℕ) (f : ℕ → ℚ) : rsum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum, List.range_succ, List.foldl_append, ← rsum, ih, sum_range_succ]; rfl

theorem rsum_cast (n : ℕ) (f : ℕ → ℚ) : ((rsum n f : ℚ) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  rw [rsum_eq]; push_cast; rfl

def balOk (G : GQ) : Bool :=
  vanish ((List.range G.n).map (fun k => (k, G.w k - G.q k - G.r k))
    ++ (List.range' 1 (G.n - 1)).map fun j => (G.par j, -G.w j))
  && decide (rsum G.n (fun k => G.w k * (G.a k + if k = 0 then 0 else G.h k)
      + (G.q k * (G.H k + G.b k - G.y k) + G.r k * G.L k)) = 0)
  && decide (rsum G.n (fun k => G.q k + G.r k) = 1) && decide (rsum G.n G.r < 1)

theorem bal_ok {G : GQ} (hn : 0 < G.n) (h : balOk G = true) {ρ : ℕ → Fin 2 → ℝ} {y l : Fin 2 → ℝ}
    {l' : ℕ → ℝ} (ρ0 : ∀ i < G.n, ∀ j, 0 ≤ ρ i j) (ρ1 : ∀ i < G.n, ∑ j, ρ i j = 1)
    (hy : ∀ i < G.n, (G.y i : ℝ) = ∑ j, ρ i j * y j) (hl : ∀ i < G.n, l' i = ∑ j, ρ i j * l j) :
    Bal (G.wl l') ρ y l ∧ ∑ i ∈ range (G.wl l').n, (G.wl l').r i < 1 := by
  simp only [balOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨fun k hk => ?_, ?_, ?_, ρ0, ρ1, hy, hl⟩, ?_⟩
  · have := vanish_sound h1 fun j => if j = k then 1 else 0
    rw [ev_append] at this
    have a1 : ev (fun j => if j = k then 1 else 0)
        ((List.range G.n).map fun k => (k, G.w k - G.q k - G.r k))
        = (G.w k : ℝ) - G.q k - G.r k := by
      rw [ev, List.map_map]
      show ∑ i ∈ range G.n, _ = _
      simp only [Function.comp_def]
      rw [sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · intro hk'; exact absurd (mem_range.2 hk) hk'
    have a2 : ev (fun j => if j = k then 1 else 0)
        ((List.range' 1 (G.n - 1)).map fun j => (G.par j, -G.w j))
        = - ∑ j ∈ Ico 1 G.n, if G.par j = k then (G.w j : ℝ) else 0 := by
      rw [ev, List.map_map, ← sum_neg_distrib]
      show ∑ j ∈ Ico 1 G.n, _ = _
      refine sum_congr rfl fun j _ => ?_
      simp only [Function.comp_def]
      split_ifs <;> simp
    rw [a1, a2] at this
    show (G.w k : ℝ) = (G.q k + G.r k) + ∑ j ∈ Ico 1 G.n, if G.par j = k then (G.w j : ℝ) else 0
    linarith
  · have := congrArg (fun q : ℚ => (q : ℝ)) h2
    simp only [rsum_cast] at this
    push_cast at this
    rw [sum_add_distrib] at this
    have e : ∑ k ∈ range G.n, (G.w k : ℝ) * (G.a k + ((if k = 0 then 0 else G.h k : ℚ) : ℝ))
        = ∑ k ∈ range G.n, (G.w k : ℝ) * G.a k + ∑ k ∈ Ico 1 G.n, (G.w k : ℝ) * G.h k := by
      rw [r0 hn, r0 hn fun k => (G.w k : ℝ) * G.a k, ite_eq_left rfl, Rat.cast_zero, add_zero, add_assoc,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [ite_eq_right (by have := (mem_Ico.1 hk).1; omega), mul_add]
    rw [e] at this
    exact this
  · have := congrArg (fun q : ℚ => (q : ℝ)) h3
    simp only [rsum_cast] at this
    push_cast at this
    exact this
  · have : ((rsum G.n G.r : ℚ) : ℝ) < 1 := by exact_mod_cast h4
    rw [rsum_cast] at this
    exact this

/-! ### One stop -/

section Stop
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `StopOK` with a single comparison point. -/
def StopE (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t c lam t' c' M A₀ A B σ ρ : ℝ) : Prop :=
  ∃ p : Use, p.Ok ∧ p.μ = M ∧ t' * (p.μ * p.u) ≤ A ∧ t' * (p.μ * (1 - p.u - p.y)) ≤ B ∧
    t' * (p.μ * p.y) ≤ t ∧ A + B = M - 1 ∧ ∀ δ u y : V,
      σ * ‖y‖ ^ 2 - ρ * ‖u‖ ^ 2 ≤ (A + B) * ‖δ‖ ^ 2 - 2 * (A - A₀) * ⟪δ, u⟫
      + c * ‖δ - y‖ ^ 2 + 2 * lam * A₀ * ⟪δ, y⟫ - c' * (p.μ * ‖δ - (p.u • u + p.y • y)‖ ^ 2)

theorem StopE.single {t c lam t' c' M A₀ A B σ ρ : ℝ} (h : StopE V t c lam t' c' M A₀ A B σ ρ) :
    StopOK V t c lam t' c' M A₀ A B σ ρ := by
  have := StopOK.mix (x := 0) le_rfl zero_le_one h h
  simpa using this

theorem form2 {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z ^ 2 ≤ a * b) (u y : V) :
    0 ≤ a * ‖u‖ ^ 2 + 2 * z * ⟪u, y⟫ + b * ‖y‖ ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · have : z = 0 := by rw [zero_mul] at hz; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg _))
    subst this; simp; positivity
  · have h : a * (a * ‖u‖ ^ 2 + 2 * z * ⟪u, y⟫ + b * ‖y‖ ^ 2)
        = ‖a • u + z • y‖ ^ 2 + (a * b - z ^ 2) * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, conj_trivial]
      ring
    refine le_of_mul_le_mul_left ?_ ha
    rw [mul_zero, h]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))

theorem form3 {p x z a b c : ℝ} (h : (0 < p ∧ 0 ≤ p * a - x ^ 2 ∧ 0 ≤ p * b - z ^ 2 ∧
      (p * c - x * z) ^ 2 ≤ (p * a - x ^ 2) * (p * b - z ^ 2)) ∨
      (p = 0 ∧ x = 0 ∧ z = 0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ c ^ 2 ≤ a * b)) (δ u y : V) :
    0 ≤ p * ‖δ‖ ^ 2 + 2 * x * ⟪δ, u⟫ + 2 * z * ⟪δ, y⟫ + a * ‖u‖ ^ 2 + 2 * c * ⟪u, y⟫
      + b * ‖y‖ ^ 2 := by
  rcases h with ⟨hp, h1, h2, h3⟩ | ⟨rfl, rfl, rfl, h1, h2, h3⟩
  · have e : p * (p * ‖δ‖ ^ 2 + 2 * x * ⟪δ, u⟫ + 2 * z * ⟪δ, y⟫ + a * ‖u‖ ^ 2 + 2 * c * ⟪u, y⟫
        + b * ‖y‖ ^ 2) = ‖p • δ + (x • u + z • y)‖ ^ 2
        + ((p * a - x ^ 2) * ‖u‖ ^ 2 + 2 * (p * c - x * z) * ⟪u, y⟫
          + (p * b - z ^ 2) * ‖y‖ ^ 2) := by
      rw [norm_add_sq_real, norm_add_sq_real]
      simp only [norm_smul, inner_add_right, inner_smul_left, inner_smul_right, mul_pow,
        Real.norm_eq_abs, sq_abs, conj_trivial]
      ring
    refine le_of_mul_le_mul_left ?_ hp
    rw [mul_zero, e]
    exact add_nonneg (sq_nonneg _) (form2 h1 h2 h3 u y)
  · have := form2 h1 h2 h3 u y
    simp only [mul_zero, zero_mul, zero_add]
    linarith

/-- The rational test for one stop, with a proposed comparison point `(pu, py)`. -/
def stopChk (t c lam t' c' M A₀ A B σ ρ pu py : ℚ) : Bool :=
  let w := c' * M
  let p := A + B + c - w
  let x := w * pu - (A - A₀)
  let z := lam * A₀ + w * py - c
  let a := ρ - w * pu ^ 2
  let b := c - w * py ^ 2 - σ
  let e := -(w * pu * py)
  decide (0 ≤ M ∧ 0 ≤ pu ∧ 0 ≤ py ∧ pu + py ≤ 1 ∧ t' * (M * pu) ≤ A ∧ t' * (M * (1 - pu - py)) ≤ B
    ∧ t' * (M * py) ≤ t ∧ A + B = M - 1) &&
  if p = 0 then decide (x = 0 ∧ z = 0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ e ^ 2 ≤ a * b)
  else
    let a' := p * a - x ^ 2
    let b' := p * b - z ^ 2
    decide (0 < p ∧ 0 ≤ a' ∧ 0 ≤ b' ∧ (p * e - x * z) ^ 2 ≤ a' * b')

theorem stop_ok {t c lam t' c' M A₀ A B σ ρ pu py : ℚ}
    (h : stopChk t c lam t' c' M A₀ A B σ ρ pu py = true) :
    StopE V t c lam t' c' M A₀ A B σ ρ := by
  simp only [stopChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := h
  have g4 : (pu : ℝ) + py ≤ 1 := by exact_mod_cast h4
  have g5 : (t' : ℝ) * (M * pu) ≤ A := by exact_mod_cast h5
  have g6 : (t' : ℝ) * (M * (1 - pu - py)) ≤ B := by exact_mod_cast h6
  have g7 : (t' : ℝ) * (M * py) ≤ t := by exact_mod_cast h7
  have g8 : (A : ℝ) + B = M - 1 := by exact_mod_cast h8
  refine ⟨⟨M, pu, py⟩, ⟨rc0 h1, rc0 h2, rc0 h3, g4⟩, rfl, g5, g6, g7, g8, fun δ u y => ?_⟩
  have key := form3 (V := V) (p := (A : ℝ) + B + c - c' * M) (x := (c' : ℝ) * M * pu - (A - A₀))
    (z := (lam : ℝ) * A₀ + c' * M * py - c) (a := (ρ : ℝ) - c' * M * pu ^ 2)
    (b := (c : ℝ) - c' * M * py ^ 2 - σ) (c := -((c' : ℝ) * M * pu * py)) (by
      split_ifs at h9 with hp
      · right
        obtain ⟨g1, g2, g3, g4, g5⟩ := of_decide_eq_true h9
        exact ⟨by exact_mod_cast hp, by exact_mod_cast g1, by exact_mod_cast g2,
          by exact_mod_cast g3, by exact_mod_cast g4, by exact_mod_cast g5⟩
      · left
        obtain ⟨g1, g2, g3, g4⟩ := of_decide_eq_true h9
        exact ⟨by exact_mod_cast g1, by exact_mod_cast g2, by exact_mod_cast g3,
          by exact_mod_cast g4⟩) δ u y
  have e1 := norm_sub_sq_real δ y
  have e2 : ‖δ - ((pu : ℝ) • u + (py : ℝ) • y)‖ ^ 2 = ‖δ‖ ^ 2 - 2 * (pu * ⟪δ, u⟫ + py * ⟪δ, y⟫)
      + (pu ^ 2 * ‖u‖ ^ 2 + 2 * pu * py * ⟪u, y⟫ + py ^ 2 * ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [norm_smul, inner_add_right, inner_smul_left, inner_smul_right, mul_pow,
      Real.norm_eq_abs, sq_abs, conj_trivial]
    ring
  simp only
  rw [e1, e2]
  linarith

end Stop

/-! ### One action at one endpoint -/

/-- Labels of an action. -/
structure Lab where
  t : ℚ
  c : ℚ
  lam : ℚ
  te : ℕ → ℚ
  ce : ℕ → ℚ
  tl : ℕ → ℚ
  cl : ℕ → ℚ

structure EndOk (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : GQ) (m : MQ) (κ : ℕ → ℚ) (χ : ℚ) (A : Lab) : Prop where
  t₀ : (m.t₀ : ℝ) ≤ A.t
  early_t : ∀ k, 1 ≤ k → k < G.n → (m.pi k : ℝ) * A.te k ≤ m.u k
  early_c : ∀ k, 1 ≤ k → k < G.n → (m.pi k : ℝ) * A.ce k ≤ 2 * m.u k + κ k
  last_t : ∀ i < G.n, (0 : ℝ) ≤ A.tl i
  center : ∀ i < G.n, (m.A₀ i : ℝ) = χ * (m.M i * G.b i - G.y i) ∧ (0 : ℝ) < m.A₀ i
  stop : ∃ σ : ℕ → ℚ, (m.diag : ℝ) ≤ (∑ i ∈ range G.n, (G.q i : ℝ) * σ i) ∧ ∀ i < G.n,
    StopE V A.t A.c A.lam (A.tl i) (A.cl i) (m.M i) (m.A₀ i) (m.A i) (m.B i) (σ i) (m.ρ i)

/-- Proposed comparison point and payment (not trusted). -/
def propose (t c lam t' c' M A₀ A B ρ : ℚ) : ℚ × ℚ × ℚ :=
  let D := M - 1
  let e := if D = 0 then 0 else (A - A₀) / D
  let w := c' * M
  -- the whole square is used
  if t' ≠ 0 ∧ e ≠ 0 ∧ 0 < e ∧ (ρ ≤ D * e ^ 2 + 1 / 10 ^ 30) then (e, 0, 0) else
  if c = 0 ∧ lam = 0 then (0, 0, 0) else
  let r := if ρ = 0 then 0 else D * D * e ^ 2 / ρ
  let vr := D - r + c - w
  if vr ≤ 0 then (0, 0, 0) else
  let al := if t' = 0 then 0 else
    let lo := max 0 (1 - B / (M * t'))
    let hi := min 1 (t / (M * t'))
    min hi (max lo ((c - lam * A₀) / (D + c - r)))
  let al := mkRat (al * 10 ^ 40).floor (10 ^ 40)
  let al := if t' ≠ 0 ∧ al < 1 - B / (M * t') then al + 1 / 10 ^ 40 else al
  let σ := c - w * al ^ 2 - (c - w * al - lam * A₀) ^ 2 / vr
  (0, al, mkRat ((σ * 10 ^ 30).floor - 1) (10 ^ 30))

def endOk (G : GQ) (m : MQ) (κ : ℕ → ℚ) (χ : ℚ) (A : Lab) : Bool :=
  let pr := (Array.range G.n).map fun i =>
    propose A.t A.c A.lam (A.tl i) (A.cl i) (m.M i) (m.A₀ i) (m.A i) (m.B i) (m.ρ i)
  decide (m.t₀ ≤ A.t)
  && (List.range' 1 (G.n - 1)).all (fun k =>
      decide (m.pi k * A.te k ≤ m.u k ∧ m.pi k * A.ce k ≤ 2 * m.u k + κ k))
  && (List.range G.n).all (fun i =>
      let p := pr.getD i (0, 0, 0)
      decide (0 ≤ A.tl i ∧ m.A₀ i = χ * (m.M i * G.b i - G.y i) ∧ 0 < m.A₀ i)
      && stopChk A.t A.c A.lam (A.tl i) (A.cl i) (m.M i) (m.A₀ i) (m.A i) (m.B i) p.2.2 (m.ρ i)
        p.1 p.2.1)
  && decide (m.diag ≤ rsum G.n fun i => G.q i * (pr.getD i (0, 0, 0)).2.2)

theorem end_ok {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {G : GQ} {m : MQ}
    {κ : ℕ → ℚ} {χ : ℚ} {A : Lab} (h : endOk G m κ χ A = true) : EndOk V G m κ χ A := by
  simp only [endOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  set pr := (Array.range G.n).map fun i =>
    propose A.t A.c A.lam (A.tl i) (A.cl i) (m.M i) (m.A₀ i) (m.A i) (m.B i) (m.ρ i)
  have h2' : ∀ k, 1 ≤ k → k < G.n → _ := fun k k1 k2 =>
    h2 k (by rw [List.mem_range'_1]; omega)
  refine ⟨by exact_mod_cast h1, fun k k1 k2 => by exact_mod_cast (h2' k k1 k2).1,
    fun k k1 k2 => by exact_mod_cast (h2' k k1 k2).2, fun i hi => rc0 (h3 i hi).1.1,
    fun i hi => ⟨by exact_mod_cast (h3 i hi).1.2.1, by exact_mod_cast (h3 i hi).1.2.2⟩,
    fun i => (pr.getD i (0, 0, 0)).2.2, ?_, fun i hi => stop_ok (h3 i hi).2⟩
  have : (m.diag : ℝ) ≤ ((rsum G.n fun i => G.q i * (pr.getD i (0, 0, 0)).2.2 : ℚ) : ℝ) := by
    exact_mod_cast h4
  rw [rsum_cast] at this
  push_cast at this
  exact this

/-! ### Trees with one set of multipliers -/

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Cert.wl {G : GQ} {m : Mult} {Q : (Atom → V) → ℝ} {κ : ℕ → ℝ} (h : Cert V G.geo m Q κ)
    (l : ℕ → ℝ) : Cert V (G.wl l) m Q κ :=
  ⟨h.main, h.quad, h.psd, h.sub, h.Upos, h.νpos, h.Cpos, h.Cmpos, h.ηpos, h.upos, h.pipos⟩

theorem transfer_single {G : GQ} {m : MQ} {κ : ℕ → ℚ} {χ : ℚ} {A : Lab}
    (hE : EndOk V G m κ χ A) (hχ : 0 < χ) (hq : 0 < ∑ i ∈ range G.n, (G.q i : ℝ))
    {l d db : ℕ → ℝ}
    (hg : ∀ k, 1 ≤ k → k < G.n → (m.γ k : ℝ) ≤ m.pi k * ((1 - d k) * (G.a k : ℝ) ^ 2))
    (hl : ∀ i < G.n, l i ≤ m.M i * ((1 - db i) * (G.b i : ℝ) ^ 2)) :
    Transfer V (G.wl l) m.mult (fun k => κ k) A.t A.c d (fun k => A.te k) (fun k => A.ce k) db
      (fun k => A.tl k) (fun k => A.cl k) := by
  obtain ⟨σ, h1, h2⟩ := hE.stop
  exact ⟨hE.t₀, hg, hE.early_t, hE.early_c, hl, hE.last_t,
    ⟨χ, by exact_mod_cast hχ, hE.center⟩, hq, A.lam, fun i => σ i, h1, fun i hi => (h2 i hi).single⟩

end

/-! ### Mixing two endpoints -/

noncomputable def scl (x : ℝ) (L : List (ℕ × ℕ × ℝ)) : List (ℕ × ℕ × ℝ) :=
  L.map fun c => (c.1, c.2.1, x * c.2.2)

theorem scl_sum (x : ℝ) (L : List (ℕ × ℕ × ℝ)) (φ : ℕ → ℕ → ℝ) :
    ((scl x L).map fun c => c.2.2 * φ c.1 c.2.1).sum
      = x * (L.map fun c => c.2.2 * φ c.1 c.2.1).sum := by
  induction L with
  | nil => simp [scl]
  | cons c L ih => simp only [scl, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

noncomputable def Mult.mix (x : ℝ) (m m' : Mult) : Mult where
  pi k := (1 - x) * m.pi k + x * m'.pi k
  γ k := (1 - x) * m.γ k + x * m'.γ k
  u k := (1 - x) * m.u k + x * m'.u k
  U := scl (1 - x) m.U ++ scl x m'.U
  ν k := (1 - x) * m.ν k + x * m'.ν k
  C := scl (1 - x) m.C ++ scl x m'.C
  Cm k := (1 - x) * m.Cm k + x * m'.Cm k
  η k := (1 - x) * m.η k + x * m'.η k
  M k := (1 - x) * m.M k + x * m'.M k
  A₀ k := (1 - x) * m.A₀ k + x * m'.A₀ k
  A k := (1 - x) * m.A k + x * m'.A k
  B k := (1 - x) * m.B k + x * m'.B k
  ρ k := (1 - x) * m.ρ k + x * m'.ρ k
  diag := (1 - x) * m.diag + x * m'.diag
  t₀ := (1 - x) * m.t₀ + x * m'.t₀

theorem mix_nonneg {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1 - x) * a + x * b := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg h0 hb)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Cert.mix {D : Geo} {m m' : Mult} {Q Q' : (Atom → V) → ℝ} {κ κ' : ℕ → ℝ} {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : Cert V D m Q κ) (h' : Cert V D m' Q' κ') :
    Cert V D (Mult.mix x m m') (fun v => (1 - x) * Q v + x * Q' v)
      fun k => (1 - x) * κ k + x * κ' k := by
  have hx : 0 ≤ 1 - x := by linarith
  have mem : ∀ {L L' : List (ℕ × ℕ × ℝ)} {c}, c ∈ scl (1 - x) L ++ scl x L' →
      ∃ c', (c' ∈ L ∨ c' ∈ L') ∧ c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ (0 ≤ c'.2.2 → 0 ≤ c.2.2) := by
    intro L L' c hc
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨c', h1, rfl⟩ := List.mem_map.1 hc
    · exact ⟨c', Or.inl h1, rfl, rfl, fun h => mul_nonneg hx h⟩
    · exact ⟨c', Or.inr h1, rfl, rfl, fun h => mul_nonneg h0 h⟩
  refine ⟨fun e f fy fm v => ?_, (h.quad.mul _).add (h'.quad.mul _),
    fun v => mix_nonneg h0 h1 (h.psd v) (h'.psd v), fun k k1 k2 v hv => ?_, fun c hc => ?_,
    fun k k1 k2 => mix_nonneg h0 h1 (h.νpos k k1 k2) (h'.νpos k k1 k2), fun c hc => ?_,
    fun k k2 => mix_nonneg h0 h1 (h.Cmpos k k2) (h'.Cmpos k k2),
    fun k k2 => mix_nonneg h0 h1 (h.ηpos k k2) (h'.ηpos k k2),
    fun k k1 k2 => mix_nonneg h0 h1 (h.upos k k1 k2) (h'.upos k k1 k2),
    fun k k1 k2 => mix_nonneg h0 h1 (h.pipos k k1 k2) (h'.pipos k k1 k2)⟩
  · have a := mul_le_mul_of_nonneg_left (h.main e f fy fm v) hx
    have b := mul_le_mul_of_nonneg_left (h'.main e f fy fm v) h0
    refine (add_le_add a b).trans (le_of_eq ?_)
    have s : ∀ (s : Finset ℕ) (g g' : ℕ → ℝ), ∑ k ∈ s, ((1 - x) * g k + x * g' k)
        = (1 - x) * ∑ k ∈ s, g k + x * ∑ k ∈ s, g' k := fun s g g' => by
      rw [sum_add_distrib, mul_sum, mul_sum]
    have l1 : lhs D (Mult.mix x m m') e f fy fm v
        = (1 - x) * lhs D m e f fy fm v + x * lhs D m' e f fy fm v := by
      have e1 := s (range D.n)
        (fun i => D.q i * (2 * (m.M i * D.b i - D.y i) * fm
          - m.A i * (2 * D.b i * f (D.n - 1) + ‖v (.z i) - D.H i • v (.g i) - v (.z (D.n - 1))‖ ^ 2)
          - m.B i * (2 * D.b i * fm + ‖v (.z i) - D.H i • v (.g i)‖ ^ 2)
          + (m.A i - m.ρ i) * ‖v (.z (D.n - 1))‖ ^ 2))
        (fun i => D.q i * (2 * (m'.M i * D.b i - D.y i) * fm
          - m'.A i * (2 * D.b i * f (D.n - 1) + ‖v (.z i) - D.H i • v (.g i) - v (.z (D.n - 1))‖ ^ 2)
          - m'.B i * (2 * D.b i * fm + ‖v (.z i) - D.H i • v (.g i)‖ ^ 2)
          + (m'.A i - m'.ρ i) * ‖v (.z (D.n - 1))‖ ^ 2))
      have e2 : ∑ i ∈ range D.n, D.q i * (2 * ((Mult.mix x m m').M i * D.b i - D.y i) * fm
          - (Mult.mix x m m').A i * (2 * D.b i * f (D.n - 1)
            + ‖v (.z i) - D.H i • v (.g i) - v (.z (D.n - 1))‖ ^ 2)
          - (Mult.mix x m m').B i * (2 * D.b i * fm + ‖v (.z i) - D.H i • v (.g i)‖ ^ 2)
          + ((Mult.mix x m m').A i - (Mult.mix x m m').ρ i) * ‖v (.z (D.n - 1))‖ ^ 2) = _ :=
        (sum_congr rfl fun i _ => by simp only [Mult.mix]; ring).trans e1
      simp only [lhs, e2]
      simp only [Mult.mix]
      ring
    have l2 : rhs D (Mult.mix x m m') e f fy fm v
        = (1 - x) * rhs D m e f fy fm v + x * rhs D m' e f fy fm v := by
      have e1 := s (Ico 1 D.n)
        (fun k => m.pi k * (e k - 2 * D.a k * f k) - m.γ k * ‖v (.g k)‖ ^ 2
          + m.u k * (2 * D.a k * f k + ‖sv D v k - v (.z k)‖ ^ 2 - e k))
        (fun k => m'.pi k * (e k - 2 * D.a k * f k) - m'.γ k * ‖v (.g k)‖ ^ 2
          + m'.u k * (2 * D.a k * f k + ‖sv D v k - v (.z k)‖ ^ 2 - e k))
      have e2 : ∑ k ∈ Ico 1 D.n, ((Mult.mix x m m').pi k * (e k - 2 * D.a k * f k)
          - (Mult.mix x m m').γ k * ‖v (.g k)‖ ^ 2
          + (Mult.mix x m m').u k * (2 * D.a k * f k + ‖sv D v k - v (.z k)‖ ^ 2 - e k)) = _ :=
        (sum_congr rfl fun k _ => by simp only [Mult.mix]; ring).trans e1
      have e3 := s (Ico 1 D.n) (fun k => m.ν k * cv D e v k fy (v .y))
        fun k => m'.ν k * cv D e v k fy (v .y)
      have e4 : ∑ k ∈ Ico 1 D.n, (Mult.mix x m m').ν k * cv D e v k fy (v .y) = _ :=
        (sum_congr rfl fun k _ => by simp only [Mult.mix]; ring).trans e3
      have e5 := s (range D.n) (fun i => m.Cm i * gap f v i fm 0) fun i => m'.Cm i * gap f v i fm 0
      have e6 : ∑ i ∈ range D.n, (Mult.mix x m m').Cm i * gap f v i fm 0 = _ :=
        (sum_congr rfl fun k _ => by simp only [Mult.mix]; ring).trans e5
      have e7 := s (range D.n) (fun i => m.η i * gap f v i fy (v .y))
        fun i => m'.η i * gap f v i fy (v .y)
      have e8 : ∑ i ∈ range D.n, (Mult.mix x m m').η i * gap f v i fy (v .y) = _ :=
        (sum_congr rfl fun k _ => by simp only [Mult.mix]; ring).trans e7
      simp only [rhs, e2, e4, e6, e8]
      simp only [Mult.mix, List.map_append, List.sum_append]
      rw [scl_sum _ _ fun i j => cv D e v i (f j) (v (.z j)),
        scl_sum _ _ fun i j => cv D e v i (f j) (v (.z j)),
        scl_sum _ _ fun i j => gap f v j (f i) (v (.z i)),
        scl_sum _ _ fun i j => gap f v j (f i) (v (.z i))]
      ring
    rw [l1, l2]; ring
  · have a := mul_le_mul_of_nonneg_left (h.sub k k1 k2 v hv) hx
    have b := mul_le_mul_of_nonneg_left (h'.sub k k1 k2 v hv) h0
    linarith
  · obtain ⟨c', h2, e1, e2, e3⟩ := mem hc
    rw [e1, e2]
    rcases h2 with h2 | h2
    · have := h.Upos c' h2; exact ⟨e3 this.1, this.2⟩
    · have := h'.Upos c' h2; exact ⟨e3 this.1, this.2⟩
  · obtain ⟨c', h2, _, _, e3⟩ := mem hc
    exact e3 (h2.elim (h.Cpos c') (h'.Cpos c'))

theorem transfer_mix {G : GQ} {m m' : MQ} {κ κ' : ℕ → ℚ} {χ : ℚ} {A : Lab} {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hE : EndOk V G m κ χ A) (hE' : EndOk V G m' κ' χ A) (hχ : 0 < χ)
    (hq : 0 < ∑ i ∈ range G.n, (G.q i : ℝ)) {l d db : ℕ → ℝ}
    (hg : ∀ k, 1 ≤ k → k < G.n → (1 - x) * (m.γ k : ℝ) + x * m'.γ k
      ≤ ((1 - x) * m.pi k + x * m'.pi k) * ((1 - d k) * (G.a k : ℝ) ^ 2))
    (hl : ∀ i < G.n, l i ≤ ((1 - x) * m.M i + x * m'.M i) * ((1 - db i) * (G.b i : ℝ) ^ 2)) :
    Transfer V (G.wl l) (Mult.mix x m.mult m'.mult) (fun k => (1 - x) * (κ k : ℝ) + x * κ' k)
      A.t A.c d (fun k => A.te k) (fun k => A.ce k) db (fun k => A.tl k) (fun k => A.cl k) := by
  have hx : 0 ≤ 1 - x := by linarith
  obtain ⟨σ, s1, s2⟩ := hE.stop
  obtain ⟨σ', s1', s2'⟩ := hE'.stop
  refine ⟨?_, hg, fun k k1 k2 => ?_, fun k k1 k2 => ?_, hl, hE.last_t,
    ⟨χ, by exact_mod_cast hχ, fun i hi => ⟨?_, ?_⟩⟩, hq, A.lam,
    fun i => (1 - x) * σ i + x * σ' i, ?_, fun i hi => StopOK.mix h0 h1 (s2 i hi) (s2' i hi)⟩
  · have a := mul_le_mul_of_nonneg_left hE.t₀ hx
    have b := mul_le_mul_of_nonneg_left hE'.t₀ h0
    show (1 - x) * (m.t₀ : ℝ) + x * m'.t₀ ≤ A.t
    linarith
  · have a := mul_le_mul_of_nonneg_left (hE.early_t k k1 k2) hx
    have b := mul_le_mul_of_nonneg_left (hE'.early_t k k1 k2) h0
    show ((1 - x) * (m.pi k : ℝ) + x * m'.pi k) * A.te k ≤ (1 - x) * m.u k + x * m'.u k
    linarith
  · have a := mul_le_mul_of_nonneg_left (hE.early_c k k1 k2) hx
    have b := mul_le_mul_of_nonneg_left (hE'.early_c k k1 k2) h0
    show ((1 - x) * (m.pi k : ℝ) + x * m'.pi k) * A.ce k
      ≤ 2 * ((1 - x) * m.u k + x * m'.u k) + ((1 - x) * κ k + x * κ' k)
    linarith
  · show (1 - x) * (m.A₀ i : ℝ) + x * m'.A₀ i
      = χ * (((1 - x) * m.M i + x * m'.M i) * G.b i - G.y i)
    rw [(hE.center i hi).1, (hE'.center i hi).1]; ring
  · show 0 < (1 - x) * (m.A₀ i : ℝ) + x * m'.A₀ i
    have a := (hE.center i hi).2
    have b := (hE'.center i hi).2
    rcases h0.eq_or_lt with rfl | h
    · simpa using a
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx a.le) (mul_pos h b)
  · have a := mul_le_mul_of_nonneg_left s1 hx
    have b := mul_le_mul_of_nonneg_left s1' h0
    show (1 - x) * (m.diag : ℝ) + x * m'.diag
      ≤ ∑ i ∈ range G.n, (G.q i : ℝ) * ((1 - x) * σ i + x * σ' i)
    refine (add_le_add a b).trans (le_of_eq ?_)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

end

end Rec
