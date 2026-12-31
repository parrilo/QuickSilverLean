import LeanCertificates.Upper.Price

/-!
# The work inequality

`rangeOk` checks one action on the knots `m0, …, m1`; `lowOk` checks it below the first knot.
Between knots all positions are affine in the allowance, so `edge_sound` applies edge by edge.
-/

open Finset

namespace Rec

/-- Weight, label and ratio of a child, as integers over `SC`. -/
structure Edge where
  w : ℕ
  c : ℕ
  r : ℕ

def upN (q : ℚ) : ℕ := (q * SC).ceil.toNat
def dnN (q : ℚ) : ℕ := (q * SC).floor.toNat

theorem upN_ge (q : ℚ) : (q : ℝ) * SC ≤ upN q := by
  have h2 : q * SC ≤ ((q * SC).ceil : ℚ) := Rat.le_ceil
  have h3 : (q * SC).ceil ≤ ((q * SC).ceil.toNat : ℤ) := Int.self_le_toNat _
  have h4 : q * SC ≤ (((q * SC).ceil.toNat : ℤ) : ℚ) := h2.trans (by exact_mod_cast h3)
  exact_mod_cast h4

theorem dnN_le {q : ℚ} (hq : 0 ≤ q) : (dnN q : ℝ) ≤ q * SC := by
  have h0 : 0 ≤ (q * SC).floor := Rat.le_floor_iff.2 (by push_cast; positivity)
  have h2 : ((q * SC).floor : ℚ) ≤ q * SC := Rat.floor_le _
  have h3 : ((q * SC).floor.toNat : ℤ) = (q * SC).floor := Int.toNat_of_nonneg h0
  have h4 : (((q * SC).floor.toNat : ℤ) : ℚ) ≤ q * SC := by rw [h3]; exact h2
  exact_mod_cast h4

theorem dnN_gt (q : ℚ) : (q : ℝ) * SC < dnN q + 1 := by
  have h1 : q * SC < (((q * SC).floor + 1 : ℤ) : ℚ) := Rat.lt_floor_add_one _
  have h2 : (q * SC).floor ≤ ((q * SC).floor.toNat : ℤ) := Int.self_le_toNat _
  have h3 : q * SC < ((((q * SC).floor.toNat : ℤ) + 1 : ℤ) : ℚ) :=
    h1.trans_le (by exact_mod_cast Int.add_le_add_right h2 1)
  exact_mod_cast h3

attribute [irreducible] upN dnN
attribute [local irreducible] loc
attribute [local irreducible] SC

variable (T : Tab)

def sums : List Edge → List Pt → List Pt → ℕ → ℕ → ℕ × ℕ
  | e :: E, a :: A, b :: B, F, H =>
    let l := T.lft e.c a b
    sums E A B (F + e.w * (a.f + l)) (H + e.w * (b.f + l))
  | _, _, _, F, H => (F, H)

def pts (E : List Edge) (X : Edge → ℕ → ℕ) (m : ℕ) : List Pt := E.map fun e => T.pt e.c (X e m)

def rows (k : ℕ) (E : List Edge) (X : Edge → ℕ → ℕ) (F₀ : ℕ) : ℕ → ℕ → List Pt → Bool
  | 0, _, _ => true
  | n + 1, m, A =>
    let B := pts T E X (m + 1)
    let s := sums T E A B F₀ F₀
    B.all T.ptOk && decide (s.1 < T.P k m * SC) && decide (s.2 < T.P k (m + 1) * SC)
      && rows k E X F₀ n (m + 1) B

def XP (e : Edge) (m : ℕ) : ℕ := T.G m * e.r / SC
def XF (e : Edge) (m : ℕ) : ℕ := SC - ((SC - T.G m) * e.r / SC + 1)

/-- Total weight of children with fixed allowance. -/
def fixedSum (E : List Edge) : Option ℕ :=
  if E.all fun e => T.ptOk (T.pt e.c e.r) then
    some (E.map fun e => e.w * (T.pt e.c e.r).f).sum else none

def earlyP (Q : Link) (A : Act) : List Edge :=
  (List.range Q.u.size).map fun i => ⟨upN (Q.We i), A.e i, dnN (Q.U i)⟩
def lastP (Q : Link) (A : Act) : List Edge :=
  (List.range Q.v.size).map fun i => ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩
def earlyF (Q : Link) (A : Act) : List Edge :=
  (List.range Q.u.size).map fun i => ⟨upN (Q.We i), A.e i, dnN (Q.d * Q.U i)⟩
def lastF (Q : Link) (A : Act) : List Edge :=
  (List.range Q.v.size).map fun i =>
    ⟨upN (Q.Wl i), A.l i, upN ((1 - Q.d * Q.V i) / (1 - Q.d))⟩

/-- Signs of weights and ratios. -/
def Link.sgn (Q : Link) : Bool :=
  decide (0 < Q.d ∧ Q.d < 1)
  && (List.range Q.u.size).all (fun i => decide (0 ≤ Q.We i ∧ 0 ≤ Q.U i))
  && (List.range Q.v.size).all fun i => decide (0 ≤ Q.Wl i ∧ 0 ≤ Q.V i)

def rangeOk (Q : Link) (A : Act) (fx : Option ℕ) (r : ℕ × ℕ) : Bool :=
  decide (r.2 < T.K ∧ T.G r.2 < SC) &&
  if Q.base ∧ (T.G r.2 : ℚ) ≤ Q.d * SC then
    let E := earlyP Q A ++ lastP Q A
    let P := pts T E (XP T) r.1
    P.all T.ptOk && rows T A.k E (XP T) 0 (r.2 - r.1) r.1 P
  else
    (!Q.base || decide (Q.d * SC ≤ (T.G r.1 : ℚ))) &&
    match fx with
    | none => false
    | some F =>
      let E := lastF Q A
      let P := pts T E (XF T) r.1
      P.all T.ptOk && rows T A.k E (XF T) F (r.2 - r.1) r.1 P

variable {T}

theorem sums_map (E : List Edge) (x y : Edge → Pt) (F H : ℕ) :
    sums T E (E.map x) (E.map y) F H
      = (F + (E.map fun e => e.w * ((x e).f + T.lft e.c (x e) (y e))).sum,
         H + (E.map fun e => e.w * ((y e).f + T.lft e.c (x e) (y e))).sum) := by
  induction E generalizing F H with
  | nil => simp [sums]
  | cons e E ih =>
    simp only [List.map_cons, sums, ih, List.sum_cons]
    ext <;> simp only <;> ring

theorem list_chord {E : List Edge} {h : Edge → ℝ} {θ : ℝ} {F H : Edge → ℕ}
    (hh : ∀ e ∈ E, h e ≤ (1 - θ) * (F e : ℝ) + θ * H e) :
    (E.map fun e => (e.w : ℝ) * h e).sum
      ≤ (1 - θ) * ((E.map fun e => e.w * F e).sum : ℕ) + θ * ((E.map fun e => e.w * H e).sum : ℕ) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    have h1 := ih fun e he => hh e (List.mem_cons_of_mem _ he)
    have h2 := mul_le_mul_of_nonneg_left (hh e List.mem_cons_self) (Nat.cast_nonneg e.w)
    simp only [List.map_cons, List.sum_cons]
    push_cast at h1 ⊢
    linarith

theorem rows_sound (h : T.Ok) {k : ℕ} {E : List Edge} {X : Edge → ℕ → ℕ} {F₀ : ℕ}
    (hX : ∀ e m, m + 1 < T.K → X e m ≤ X e (m + 1)) {n m₀ : ℕ} (hn : m₀ + n < T.K)
    (h0 : (pts T E X m₀).all T.ptOk = true) (hr : rows T k E X F₀ n m₀ (pts T E X m₀) = true)
    {m : ℕ} (h1 : m₀ ≤ m) (h2 : m < m₀ + n) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) {pos : Edge → ℝ}
    (hpos : ∀ e ∈ E, 0 < X e m → 0 < X e (m + 1) → (1 - θ) * X e m + θ * X e (m + 1) ≤ pos e) :
    (F₀ : ℝ) + (E.map fun e => (e.w : ℝ) * T.W e.c (pos e)).sum
        < SC * ((1 - θ) * T.P k m + θ * T.P k (m + 1)) ∧ ∀ e ∈ E, 0 < pos e := by
  induction n generalizing m₀ with
  | zero => omega
  | succ n ih =>
    simp only [rows, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hr
    rcases h1.eq_or_lt with rfl | h1
    · have pp : ∀ e ∈ E, T.ptOk (T.pt e.c (X e m₀)) = true ∧ T.ptOk (T.pt e.c (X e (m₀ + 1))) = true :=
        fun e he => ⟨List.all_eq_true.1 h0 _ (List.mem_map_of_mem he),
          List.all_eq_true.1 r1 _ (List.mem_map_of_mem he)⟩
      have xp : ∀ e ∈ E, 0 < (1 - θ) * (X e m₀ : ℝ) + θ * X e (m₀ + 1) := fun e he => by
        have a : (0 : ℝ) < X e m₀ := by exact_mod_cast (ptOk_loc h (pp e he).1).2
        have b : (0 : ℝ) < X e (m₀ + 1) := by exact_mod_cast (ptOk_loc h (pp e he).2).2
        rcases t0.eq_or_lt with rfl | t0
        · simpa using a
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) a.le) (mul_pos t0 b)
      have pos' : ∀ e ∈ E, (1 - θ) * (X e m₀ : ℝ) + θ * X e (m₀ + 1) ≤ pos e := fun e he =>
        hpos e he (ptOk_loc h (pp e he).1).2 (ptOk_loc h (pp e he).2).2
      refine ⟨?_, fun e he => (xp e he).trans_le (pos' e he)⟩
      rw [show sums T E (pts T E X m₀) (pts T E X (m₀ + 1)) F₀ F₀ = _ from sums_map E _ _ F₀ F₀] at r2 r3
      simp only at r2 r3
      have key := list_chord (E := E) (θ := θ) (h := fun e => T.W e.c (pos e))
        (F := fun e => (T.pt e.c (X e m₀)).f + T.lft e.c (T.pt e.c (X e m₀)) (T.pt e.c (X e (m₀ + 1))))
        (H := fun e => (T.pt e.c (X e (m₀ + 1))).f
          + T.lft e.c (T.pt e.c (X e m₀)) (T.pt e.c (X e (m₀ + 1)))) fun e he => by
          refine (W_anti h e.c (xp e he) (pos' e he)).trans ?_
          exact edge_sound h (pp e he).1 (pp e he).2 (hX e m₀ (by omega)) t0 t1
      set a := (E.map fun e => e.w * ((T.pt e.c (X e m₀)).f
        + T.lft e.c (T.pt e.c (X e m₀)) (T.pt e.c (X e (m₀ + 1))))).sum
      set b := (E.map fun e => e.w * ((T.pt e.c (X e (m₀ + 1))).f
        + T.lft e.c (T.pt e.c (X e m₀)) (T.pt e.c (X e (m₀ + 1))))).sum
      have r2' : (F₀ : ℝ) + a < T.P k m₀ * SC := by exact_mod_cast r2
      have r3' : (F₀ : ℝ) + b < T.P k (m₀ + 1) * SC := by exact_mod_cast r3
      rcases t1.eq_or_lt with rfl | t1
      · linarith
      · have := mul_lt_mul_of_pos_left r2' (by linarith : 0 < 1 - θ)
        have := mul_le_mul_of_nonneg_left r3'.le t0
        linarith
    · exact ih (by omega) r1 r4 h1 (by omega)

theorem XP_mono (h : T.Ok) (e : Edge) (m : ℕ) (hm : m + 1 < T.K) : XP T e m ≤ XP T e (m + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (h.mono m hm).le)

theorem XF_mono (h : T.Ok) (e : Edge) (m : ℕ) (hm : m + 1 < T.K) : XF T e m ≤ XF T e (m + 1) := by
  have := h.mono m hm
  have : (SC - T.G (m + 1)) * e.r / SC ≤ (SC - T.G m) * e.r / SC :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  unfold XF; omega

/-- The conclusion for one action and one allowance. -/
def Works (T : Tab) (Q : Link) (A : Act) (D : ℝ) : Prop :=
  (∀ i < Q.v.size, 0 < lastD (Q.cap D) D (Q.V i)) ∧ load T.V Q A D < T.V A.k D

theorem W_conv (h : T.Ok) {k m : ℕ} (hm : m + 1 < T.K) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    T.W k ((1 - θ) * T.G m + θ * T.G (m + 1)) = (1 - θ) * T.P k m + θ * T.P k (m + 1) := by
  have hg : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
  rw [W_mid h k hm (by nlinarith) (by nlinarith)]
  have : ((1 - θ) * (T.G m : ℝ) + θ * T.G (m + 1) - T.G m) / (T.G (m + 1) - T.G m) = θ := by
    rw [div_eq_iff (by linarith)]; ring
  rw [this]; ring

theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

theorem nat_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((((List.range n).map f).sum : ℕ) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  rw [show ((List.range n).map f).sum = ∑ i ∈ range n, f i from rfl, Nat.cast_sum]

theorem posr {a b : ℝ} (h : 0 < a * b) (hb : 0 < b) : 0 < a := by
  by_contra h1
  exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h1) hb.le))

theorem fixed_sound (h : T.Ok) {E : List Edge} {F : ℕ} (hf : fixedSum T E = some F) :
    (E.map fun e => (e.w : ℝ) * T.W e.c e.r).sum ≤ F ∧ ∀ e ∈ E, (0 : ℝ) < e.r := by
  unfold fixedSum at hf
  split_ifs at hf with h1
  obtain rfl := Option.some.inj hf
  clear hf
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.all_cons, Bool.and_eq_true] at h1
    obtain ⟨a, b⟩ := ih h1.2
    obtain ⟨o1, o2⟩ := ptOk_loc h h1.1
    have o3 : T.W e.c e.r ≤ (T.pt e.c e.r).f := val_sound h e.c o2 o1
    have o4 : (0 : ℝ) < e.r := by exact_mod_cast (show 0 < e.r from o2)
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      push_cast at a ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left o3 (Nat.cast_nonneg _)) a
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [o4, b x hx]

theorem range_sound (h : T.Ok) {Q : Link} (hQ : Q.sgn = true) {A : Act} {r : ℕ × ℕ}
    (hr : rangeOk T Q A (fixedSum T (earlyF Q A)) r = true) {m : ℕ} (h1 : r.1 ≤ m) (h2 : m < r.2)
    {D : ℝ} (d0 : (T.G m : ℝ) ≤ D * SC) (d1 : D * SC ≤ T.G (m + 1)) : Works T Q A D := by
  simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨k1, k2⟩, hr⟩ := hr
  simp only [Link.sgn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hQ
  obtain ⟨⟨⟨q0, q1⟩, qE⟩, qL⟩ := hQ
  have hm : m + 1 < T.K := by omega
  have hS := SCpos
  have hg : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
  set θ : ℝ := (D * SC - T.G m) / (T.G (m + 1) - T.G m) with hθ
  obtain ⟨t0, t1⟩ := frac_mem hg d0 d1
  rw [← hθ] at t0 t1
  have hD : D * SC = (1 - θ) * T.G m + θ * T.G (m + 1) := by
    have : θ * (T.G (m + 1) - T.G m) = D * SC - T.G m := div_mul_cancel₀ _ (by linarith)
    linarith
  have hVk : T.V A.k D = ((1 - θ) * T.P A.k m + θ * T.P A.k (m + 1)) / SC := by
    rw [Tab.V, hD, W_conv h hm t0 t1]
  have hd0 : (0 : ℝ) < Q.d := by exact_mod_cast q0
  have hd1 : (Q.d : ℝ) < 1 := by exact_mod_cast q1
  have wle : ∀ (W : ℚ) (c : ℕ) (z : ℝ), (W : ℝ) * T.V c z ≤ (upN W * T.W c (z * SC)) / (SC * SC) := by
    intro W c z
    have := mul_le_mul_of_nonneg_right (upN_ge W) (W_nonneg h c (z * SC))
    rw [Tab.V, le_div_iff₀ (by positivity)]
    calc (W : ℝ) * (T.W c (z * SC) / SC) * (SC * SC) = W * SC * T.W c (z * SC) := by field_simp
      _ ≤ _ := this
  have fin : ∀ x : ℝ, x < SC * ((1 - θ) * T.P A.k m + θ * T.P A.k (m + 1)) →
      x / (SC * SC) < T.V A.k D := fun x hx => by
    rw [hVk, div_lt_div_iff₀ (by positivity) hS]
    have := mul_lt_mul_of_pos_right hx hS
    linarith
  have hGG : T.G (m + 1) ≤ T.G r.2 := h.le (by omega) k1
  split_ifs at hr with hb
  · obtain ⟨hr1, hr2⟩ := (Bool.and_eq_true_iff).1 hr
    have hcap : Q.cap D = D := by
      have b2 : (T.G r.2 : ℝ) ≤ Q.d * SC := by exact_mod_cast hb.2
      have : D * SC ≤ Q.d * SC := by
        refine d1.trans (le_trans ?_ b2); exact_mod_cast hGG
      rw [Link.cap, ite_eq_left hb.1, min_eq_left (le_of_mul_le_mul_right this hS)]
    have key := rows_sound h (XP_mono h) (by omega : r.1 + (r.2 - r.1) < T.K) hr1 hr2 h1 (by omega)
      t0 t1 (pos := fun e => D * e.r) fun e _ _ _ => by
        have f1 : ∀ m, (XP T e m : ℝ) ≤ T.G m * e.r / SC := fun m => by
          have : ((T.G m * e.r / SC : ℕ) : ℝ) ≤ ((T.G m * e.r : ℕ) : ℝ) / SC := Nat.cast_div_le
          push_cast at this; exact this
        have a := mul_le_mul_of_nonneg_left (f1 m) (by linarith : 0 ≤ 1 - θ)
        have b := mul_le_mul_of_nonneg_left (f1 (m + 1)) t0
        refine (add_le_add a b).trans (le_of_eq ?_)
        have : D = ((1 - θ) * T.G m + θ * T.G (m + 1)) / SC := by rw [← hD]; field_simp
        rw [this]; ring
    obtain ⟨key, kp⟩ := key
    have hD0 : 0 < D := by
      have : (0 : ℝ) < T.G m := by exact_mod_cast lt_of_lt_of_le h.g0 (h.le (Nat.zero_le _) (by omega))
      exact posr (this.trans_le d0) hS
    have ld : ∀ v : ℝ, lastD D D v = D * v := fun v => by
      have : (1 : ℝ) - D ≠ 0 := by
        have : D * SC < 1 * SC := by
          rw [one_mul]; refine d1.trans_lt (lt_of_le_of_lt ?_ (by exact_mod_cast k2 : (T.G r.2 : ℝ) < SC))
          exact_mod_cast hGG
        have := lt_of_mul_lt_mul_right this hS.le
        linarith
      rw [lastD]; field_simp; ring
    have dn : ∀ {q : ℚ}, 0 ≤ q → D * (dnN q : ℝ) ≤ D * q * SC := fun hq => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (dnN_le hq) hD0.le
    refine ⟨fun i hi => ?_, ?_⟩
    · have a := kp ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩ (List.mem_append_right _
        (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      rw [hcap, ld]
      exact posr (a.trans_le (dn (qL i hi).2)) hS
    · refine lt_of_le_of_lt ?_ (fin _ key)
      rw [load, hcap, List.map_append, List.sum_append, earlyP, lastP, List.map_map, List.map_map]
      rw [show ((List.range Q.u.size).map _).sum = _ from list_range_sum _ _,
        show ((List.range Q.v.size).map _).sum = _ from list_range_sum _ _]
      rw [Nat.cast_zero, zero_add, add_div, sum_div, sum_div]
      refine add_le_add (sum_le_sum fun i hi => ?_) (sum_le_sum fun i hi => ?_)
      · have hi := mem_range.1 hi
        refine (wle _ _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        have a := kp ⟨upN (Q.We i), A.e i, dnN (Q.U i)⟩ (List.mem_append_left _
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        exact mul_le_mul_of_nonneg_left (W_anti h _ a (dn (qE i hi).2)) (Nat.cast_nonneg _)
      · have hi := mem_range.1 hi
        rw [ld]
        refine (wle _ _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        have a := kp ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩ (List.mem_append_right _
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
        exact mul_le_mul_of_nonneg_left (W_anti h _ a (dn (qL i hi).2)) (Nat.cast_nonneg _)
  · obtain ⟨hb1, hr⟩ := (Bool.and_eq_true_iff).1 hr
    have hcap : Q.cap D = Q.d := by
      rw [Link.cap]
      split_ifs with hb2
      · rw [hb2] at hb1
        have b1 : (Q.d : ℝ) * SC ≤ T.G r.1 := by
          have : Q.d * SC ≤ (T.G r.1 : ℚ) := by simpa using hb1
          exact_mod_cast this
        have b2 : (T.G r.1 : ℝ) ≤ T.G m := by exact_mod_cast h.le h1 (by omega)
        exact min_eq_right (le_of_mul_le_mul_right (b1.trans (b2.trans d0)) hS)
      · rfl
    cases hf : fixedSum T (earlyF Q A) with
    | none => rw [hf] at hr; exact absurd hr (by simp)
    | some F =>
      rw [hf] at hr
      simp only at hr
      obtain ⟨f1, f2⟩ := fixed_sound h hf
      obtain ⟨hr1, hr2⟩ := (Bool.and_eq_true_iff).1 hr
      have cr : (0 : ℝ) < 1 - Q.d := by linarith
      have key := rows_sound h (XF_mono h) (by omega : r.1 + (r.2 - r.1) < T.K) hr1 hr2 h1 (by omega)
        t0 t1 (pos := fun e => SC - (SC - D * SC) * (e.r / SC)) fun e _ x0 x1 => by
          have f1 : ∀ m, T.G m ≤ SC → 0 < XF T e m →
              (XF T e m : ℝ) ≤ SC - (SC - T.G m) * (e.r / SC) := fun m hm x0 => by
            unfold XF at x0 ⊢
            rw [Nat.cast_sub (by omega)]
            have hS' : 0 < SC := by norm_num [SC]
            have := Nat.lt_mul_div_succ ((SC - T.G m) * e.r) hS'
            have t : (((SC - T.G m) * e.r : ℕ) : ℝ) / SC ≤ (((SC - T.G m) * e.r / SC + 1 : ℕ) : ℝ) := by
              rw [div_le_iff₀ hS, mul_comm _ (SC : ℝ)]
              exact_mod_cast this.le
            rw [Nat.cast_mul, Nat.cast_sub hm] at t
            rw [mul_div_assoc] at t
            linarith
          have g1 : T.G (m + 1) ≤ SC := by omega
          have g0 : T.G m ≤ SC := (h.mono m hm).le.trans g1
          have a := mul_le_mul_of_nonneg_left (f1 m g0 x0) (by linarith : 0 ≤ 1 - θ)
          have b := mul_le_mul_of_nonneg_left (f1 (m + 1) g1 x1) t0
          refine (add_le_add a b).trans (le_of_eq ?_)
          rw [hD]; ring
      obtain ⟨key, kp⟩ := key
      have D1 : 0 ≤ SC - D * SC := by
        have : (T.G (m + 1) : ℝ) ≤ SC := by exact_mod_cast hGG.trans k2.le
        linarith
      have posL : ∀ i < Q.v.size, (SC : ℝ) - (SC - D * SC)
          * ((upN ((1 - Q.d * Q.V i) / (1 - Q.d)) : ℝ) / SC) ≤ lastD Q.d D (Q.V i) * SC := fun i _ => by
        have u := upN_ge ((1 - Q.d * Q.V i) / (1 - Q.d))
        have u' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hS).2 u) D1
        push_cast at u'
        rw [lastD]
        have : (1 - (1 - D) * ((1 - (Q.d : ℝ) * Q.V i) / (1 - Q.d))) * SC
          = SC - (SC - D * SC) * ((1 - Q.d * Q.V i) / (1 - Q.d)) := by ring
        rw [this]; linarith
      refine ⟨fun i hi => ?_, ?_⟩
      · have a := kp ⟨upN (Q.Wl i), A.l i, upN ((1 - Q.d * Q.V i) / (1 - Q.d))⟩
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
        rw [hcap]
        exact posr (a.trans_le (posL i hi)) hS
      · refine lt_of_le_of_lt ?_ (fin _ key)
        rw [load, hcap, lastF, List.map_map]
        rw [show ((List.range Q.v.size).map _).sum = _ from list_range_sum _ _]
        rw [add_div, sum_div]
        refine add_le_add ?_ (sum_le_sum fun i hi => ?_)
        · refine le_trans ?_ (div_le_div_of_nonneg_right f1 (by positivity))
          rw [earlyF, List.map_map]
          rw [show ((List.range Q.u.size).map _).sum = _ from list_range_sum _ _, sum_div]
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.1 hi
          refine (wle _ _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
          have o := f2 ⟨upN (Q.We i), A.e i, dnN (Q.d * Q.U i)⟩
            (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
          have dq := dnN_le (mul_nonneg q0.le (qE i hi).2)
          rw [Rat.cast_mul] at dq
          exact mul_le_mul_of_nonneg_left (W_anti h _ o dq) (Nat.cast_nonneg _)
        · have hi := mem_range.1 hi
          refine (wle _ _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
          have a := kp ⟨upN (Q.Wl i), A.l i, upN ((1 - Q.d * Q.V i) / (1 - Q.d))⟩
            (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
          exact mul_le_mul_of_nonneg_left (W_anti h _ a (posL i hi)) (Nat.cast_nonneg _)

/-! ### Below the first knot -/

variable (T) in
/-- The price of `c` on `[g m, g (m+1)]` lies below the tangent of its power. -/
def tanOk (c m : ℕ) : Bool :=
  let U := if m = 0 then SC else Power.upPow SC bitsT (T.G m * SC / T.G 0 + 1) SC
  let v := T.P c 0 * SC
  decide (T.P c m * U ≤ v ∧ 443 * (T.G (m + 1) - T.G m) ≤ 65536 * T.G m
    ∧ T.P c (m + 1) * U * (65536 * T.G m) ≤ v * (65536 * T.G m - 443 * (T.G (m + 1) - T.G m)))

variable (T) in
/-- First index at which the tangent test fails. -/
def tanTo (c : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | n + 1, m => if m + 1 < T.K ∧ tanOk T c m then tanTo c n (m + 1) else m

theorem tanTo_sound (c n m : ℕ) {i : ℕ} (h1 : m ≤ i) (h2 : i < tanTo T c n m) :
    i + 1 < T.K ∧ tanOk T c i = true := by
  induction n generalizing m with
  | zero => simp only [tanTo] at h2; omega
  | succ n ih =>
    simp only [tanTo] at h2
    split_ifs at h2 with h3
    · rcases h1.eq_or_lt with rfl | h1
      · exact h3
      · exact ih _ h1 h2
    · omega

theorem tan_sound (h : T.Ok) {c m : ℕ} (hm : m + 1 < T.K) (ht : tanOk T c m = true) {x : ℝ}
    (h0 : (T.G m : ℝ) ≤ x) (h1 : x ≤ T.G (m + 1)) :
    T.W c x ≤ T.P c 0 * (T.G 0 / x) ^ (tauQ : ℝ) := by
  obtain ⟨a1, a2, a3⟩ := of_decide_eq_true ht
  set U := if m = 0 then SC else Power.upPow SC bitsT (T.G m * SC / T.G 0 + 1) SC with hU
  have hS := SCpos
  have g0 : (0 : ℝ) < T.G 0 := by exact_mod_cast h.g0
  have gm : (0 : ℝ) < T.G m := by exact_mod_cast lt_of_lt_of_le h.g0 (h.le (Nat.zero_le _) (by omega))
  have hg : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
  have hx : 0 < x := by linarith
  have hu : ((T.G m : ℝ) / T.G 0) ^ (tauQ : ℝ) ≤ U / SC := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · rw [hU, ite_eq_left rfl, div_self g0.ne', Real.one_rpow, div_self hS.ne']
    rw [hU, ite_eq_right (by omega)]
    have hx : (T.G m : ℝ) / T.G 0 ≤ ((T.G m * SC / T.G 0 + 1 : ℕ) : ℝ) / SC := by
      rw [le_div_iff₀ hS]
      have : ((T.G m * SC : ℕ) : ℝ) / T.G 0 < (T.G m * SC / T.G 0 : ℕ) + 1 := by
        rw [div_lt_iff₀ g0]
        have := Nat.lt_mul_div_succ (T.G m * SC) h.g0
        rw [mul_comm (T.G 0)] at this
        exact_mod_cast this
      push_cast at this ⊢
      rw [div_mul_eq_mul_div]; exact this.le
    have := Power.upPow_sound (U := SC) (by norm_num [SC]) bitsT (T.G m / T.G 0 : ℝ) 1 _ SC
      (div_pos gm g0) hx zero_le_one (by rw [div_self hS.ne'])
    rwa [bitsT_eq, one_mul] at this
  set p : ℝ := ((T.G m : ℝ) / T.G 0) ^ (tauQ : ℝ) with hp
  have p0 : 0 < p := Real.rpow_pos_of_pos (div_pos gm g0) _
  have U0 : (0 : ℝ) < U := by
    have := p0.trans_le hu
    exact (div_pos_iff_of_pos_right hS).1 this
  set s : ℝ := (x - T.G m) / T.G m with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) gm.le
  have ex : x = T.G m * (1 + s) := by rw [hs]; field_simp; ring
  have pw : (T.G 0 / x) ^ (tauQ : ℝ) = p⁻¹ * ((1 + s) ^ (tauQ : ℝ))⁻¹ := by
    rw [hp, ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), ex]
    congr 1; field_simp
  have bern : 1 - (tauQ : ℝ) * s ≤ ((1 + s) ^ (tauQ : ℝ))⁻¹ := by
    have b := rpow_one_add_le_one_add_mul_self (s := s) (by linarith)
      (p := (tauQ : ℝ)) (by norm_num [tauQ]) (by norm_num [tauQ])
    have ts : 0 ≤ (tauQ : ℝ) * s := mul_nonneg (by norm_num [tauQ]) s0
    have q0 : (0 : ℝ) < (1 + s) ^ (tauQ : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    refine le_trans ?_ (inv_anti₀ q0 b)
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith
  set w : ℝ := (T.G (m + 1) - T.G m) / T.G m with hw
  set t : ℝ := (x - T.G m) / (T.G (m + 1) - T.G m) with ht
  obtain ⟨t0, t1⟩ := frac_mem hg h0 h1
  rw [← ht] at t0 t1
  have st : s = t * w := by
    rw [hs, ht, hw]
    have : (T.G (m + 1) : ℝ) - T.G m ≠ 0 := by linarith
    field_simp
  set L : ℝ := T.P c 0 * SC / U with hL
  have L0 : 0 ≤ L := by positivity
  have eτ : (tauQ : ℝ) = 443 / 65536 := by norm_num [tauQ]
  have b1 : (T.P c m : ℝ) ≤ L := by rw [hL, le_div_iff₀ U0]; exact_mod_cast a1
  have hgn := h.mono m hm
  have a2' : (443 : ℝ) * (T.G (m + 1) - T.G m) ≤ 65536 * T.G m := by
    have : ((443 * (T.G (m + 1) - T.G m) : ℕ) : ℝ) ≤ ((65536 * T.G m : ℕ) : ℝ) := by exact_mod_cast a2
    push_cast [Nat.cast_sub hgn.le] at this; exact this
  have w1 : (tauQ : ℝ) * w ≤ 1 := by
    rw [eτ, hw, ← mul_div_assoc, div_le_one gm]; linarith
  have b2 : (T.P c (m + 1) : ℝ) ≤ L * (1 - tauQ * w) := by
    have a3' : (T.P c (m + 1) : ℝ) * U * (65536 * T.G m)
        ≤ T.P c 0 * SC * (65536 * T.G m - 443 * (T.G (m + 1) - T.G m)) := by
      have := (Nat.cast_le (α := ℝ)).2 a3
      rw [Nat.cast_mul, Nat.cast_mul _ (65536 * T.G m - _), Nat.cast_sub a2] at this
      push_cast [Nat.cast_sub hgn.le] at this; exact this
    have e : L * (1 - tauQ * w)
        = (T.P c 0 * SC * (65536 * T.G m - 443 * (T.G (m + 1) - T.G m))) / (U * (65536 * T.G m)) := by
      rw [hL, eτ, hw]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have wx : T.W c x ≤ L * (1 - tauQ * s) := by
    rw [W_mid h c hm h0 h1, ← ht, st]
    have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 - t)
    have c2 := mul_le_mul_of_nonneg_left b2 t0
    linarith
  have ts1 : 0 ≤ 1 - (tauQ : ℝ) * s := by
    have w0 : 0 ≤ (tauQ : ℝ) * w := mul_nonneg (by norm_num [tauQ]) (div_nonneg (by linarith) gm.le)
    have := mul_le_mul t1 w1 w0 zero_le_one
    rw [st]; linarith
  have pinv : (SC : ℝ) / U ≤ p⁻¹ := by
    rw [← inv_div]; exact inv_anti₀ p0 hu
  rw [pw]
  refine wx.trans ?_
  have e : L * (1 - tauQ * s) = T.P c 0 * (SC / U * (1 - tauQ * s)) := by rw [hL]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul pinv bern ts1 (by positivity)) (Nat.cast_nonneg _)

variable (T) in
/-- For each label an index up to which the tangent test holds. -/
def tgs : Array ℕ := (Array.range T.p.size).map fun c => tanTo T c 300 0

theorem reach_sound (h : T.Ok) {c : ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x ≤ T.G ((tgs T).getD c 0)) :
    T.W c x ≤ T.P c 0 * (T.G 0 / x) ^ (tauQ : ℝ) := by
  have hK := h.K2
  have hM : ∀ i < (tgs T).getD c 0, i + 1 < T.K ∧ tanOk T c i = true := by
    intro i hi
    unfold tgs at hi
    by_cases hc : c < T.p.size
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range] at hi
      simp only [hc, ite_true, Option.map_some, Option.getD_some] at hi
      exact tanTo_sound c 300 0 (Nat.zero_le _) hi
    · simp [Array.getD, hc] at hi
  rcases pieces h x with hx | hx | ⟨m, hm, hx, hx'⟩
  · exact (W_zero h c h0 hx).le
  · by_cases hz : (tgs T).getD c 0 = 0
    · rw [hz] at h1; exact (W_zero h c h0 h1).le
    · have a := hM ((tgs T).getD c 0 - 1) (by omega)
      have : T.G ((tgs T).getD c 0) ≤ T.G (T.K - 1) := h.le (by omega) (by omega)
      have : (T.G ((tgs T).getD c 0) : ℝ) ≤ T.G (T.K - 1) := by exact_mod_cast this
      have hl : (tgs T).getD c 0 - 1 + 1 = (tgs T).getD c 0 := by omega
      refine tan_sound h a.1 a.2 ?_ (by rw [hl]; exact h1)
      refine le_trans ?_ hx
      exact_mod_cast h.le (by omega) (by omega)
  · by_cases hmt : m < (tgs T).getD c 0
    · exact tan_sound h hm (hM m hmt).2 hx hx'
    · by_cases hz : (tgs T).getD c 0 = 0
      · rw [hz] at h1; exact (W_zero h c h0 h1).le
      · have a := hM ((tgs T).getD c 0 - 1) (by omega)
        have hl : (tgs T).getD c 0 - 1 + 1 = (tgs T).getD c 0 := by omega
        refine tan_sound h a.1 a.2 ?_ (by rw [hl]; exact h1)
        refine le_trans ?_ hx
        exact_mod_cast h.le (by omega) (by omega)

variable (T) in
def lowVal (e : Edge) : ℕ := Power.upPow SC bitsT (SC * SC / e.r + 1) (T.P e.c 0)

variable (T) in
def lowEdges (tg : Array ℕ) (E : List Edge) (k : ℕ) : Bool :=
  E.all (fun e => decide (0 < e.r) && (decide (e.r < SC)
    || decide (T.G 0 * (e.r + 1) ≤ T.G (tg.getD e.c 0) * SC)))
  && decide ((E.map fun e => e.w * lowVal T e).sum < T.P k 0 * SC)

variable (T) in
def lowOk (tg : Array ℕ) (Q : Link) (A : Act) : Bool :=
  decide (Q.base = true ∧ (T.G 0 : ℚ) ≤ Q.d * SC ∧ T.G 0 < SC)
  && lowEdges T tg (earlyP Q A ++ lastP Q A) A.k

theorem low_edge (h : T.Ok) {e : Edge} {q D : ℝ} (hD : 0 < D) (hD1 : D * SC ≤ T.G 0)
    (h1 : (e.r : ℝ) ≤ q * SC) (h2 : q * SC < e.r + 1)
    (he : (decide (0 < e.r) && (decide (e.r < SC)
      || decide (T.G 0 * (e.r + 1) ≤ T.G ((tgs T).getD e.c 0) * SC))) = true) :
    0 < q ∧ T.W e.c (D * q * SC) ≤ lowVal T e * (T.G 0 / (D * SC)) ^ (tauQ : ℝ) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
  obtain ⟨r0, he⟩ := he
  have hS := SCpos
  have r0' : (0 : ℝ) < e.r := by exact_mod_cast r0
  have q0 : 0 < q := posr (r0'.trans_le h1) hS
  have g0 : (0 : ℝ) < T.G 0 := by exact_mod_cast h.g0
  have x0 : 0 < D * q * SC := by positivity
  refine ⟨q0, ?_⟩
  have hw : T.W e.c (D * q * SC) ≤ T.P e.c 0 * (T.G 0 / (D * q * SC)) ^ (tauQ : ℝ) := by
    have b : D * q * SC ≤ T.G 0 * q := by
      have := mul_le_mul_of_nonneg_right hD1 q0.le
      linarith
    rcases he with he | he
    · have : (e.r : ℝ) + 1 ≤ SC := by exact_mod_cast he
      have q1 : q < 1 := by
        have : q * SC < 1 * SC := by linarith
        exact lt_of_mul_lt_mul_right this hS.le
      exact (W_zero h e.c x0 (b.trans (mul_le_of_le_one_right g0.le q1.le))).le
    · refine reach_sound h x0 (b.trans ?_)
      have : (T.G 0 : ℝ) * (e.r + 1) ≤ T.G ((tgs T).getD e.c 0) * SC := by exact_mod_cast he
      refine le_of_mul_le_mul_right (le_trans ?_ this) hS
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2.le g0.le
  refine hw.trans ?_
  have hp : (T.G 0 / (D * q * SC)) ^ (tauQ : ℝ) = (1 / q) ^ (tauQ : ℝ)
      * (T.G 0 / (D * SC)) ^ (tauQ : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  rw [hp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hx : 1 / q ≤ ((SC * SC / e.r + 1 : ℕ) : ℝ) / SC := by
    rw [le_div_iff₀ hS]
    have : ((SC * SC : ℕ) : ℝ) / e.r < (SC * SC / e.r : ℕ) + 1 := by
      rw [div_lt_iff₀ r0']
      have := Nat.lt_mul_div_succ (SC * SC) r0
      rw [mul_comm e.r] at this
      exact_mod_cast this
    push_cast at this ⊢
    refine le_trans ?_ this.le
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ q0 r0']
    have := mul_le_mul_of_nonneg_left h1 hS.le
    linarith
  have := Power.upPow_sound (U := SC) (by norm_num [SC]) bitsT (1 / q) (T.P e.c 0 / SC : ℝ) _
    (T.P e.c 0) (by positivity) hx (by positivity) le_rfl
  rw [bitsT_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS] at this
  exact this

attribute [local irreducible] lowVal tgs Tab.W

theorem low_sound (h : T.Ok) {Q : Link} (hQ : Q.sgn = true) {A : Act}
    (hr : lowOk T (tgs T) Q A = true) {D : ℝ} (d0 : 0 < D) (d1 : D * SC ≤ T.G 0) :
    Works T Q A D := by
  simp only [lowOk, lowEdges, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := hr
  simp only [Link.sgn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hQ
  obtain ⟨⟨⟨q0, q1⟩, qE⟩, qL⟩ := hQ
  have k4 := List.all_eq_true.1 k4
  have hS := SCpos
  have hcap : Q.cap D = D := by
    have b2 : (T.G 0 : ℝ) ≤ Q.d * SC := by exact_mod_cast k2
    rw [Link.cap, ite_eq_left k1, min_eq_left (le_of_mul_le_mul_right (d1.trans b2) hS)]
  have D1 : (1 : ℝ) - D ≠ 0 := by
    have : D * SC < 1 * SC := by
      rw [one_mul]; exact d1.trans_lt (by exact_mod_cast k3)
    have := lt_of_mul_lt_mul_right this hS.le
    linarith
  have ld : ∀ v : ℝ, lastD D D v = D * v := fun v => by rw [lastD]; field_simp; ring
  set H := ((T.G 0 : ℝ) / (D * SC)) ^ (tauQ : ℝ) with hH
  have g0 : (0 : ℝ) < T.G 0 := by exact_mod_cast h.g0
  have H0 : 0 < H := Real.rpow_pos_of_pos (by positivity) _
  have eE : ∀ i < Q.u.size, 0 < (Q.U i : ℝ) ∧ T.W (A.e i) (D * Q.U i * SC)
      ≤ lowVal T ⟨upN (Q.We i), A.e i, dnN (Q.U i)⟩ * H := fun i hi => by
    have m := k4 ⟨upN (Q.We i), A.e i, dnN (Q.U i)⟩ (List.mem_append_left _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    exact low_edge h (e := ⟨upN (Q.We i), A.e i, dnN (Q.U i)⟩) (q := (Q.U i : ℝ)) d0 d1
      (dnN_le (qE i hi).2) (dnN_gt _) m
  have eL : ∀ i < Q.v.size, 0 < (Q.V i : ℝ) ∧ T.W (A.l i) (D * Q.V i * SC)
      ≤ lowVal T ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩ * H := fun i hi => by
    have m := k4 ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩ (List.mem_append_right _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    exact low_edge h (e := ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩) (q := (Q.V i : ℝ)) d0 d1
      (dnN_le (qL i hi).2) (dnN_gt _) m
  refine ⟨fun i hi => by rw [hcap, ld]; exact mul_pos d0 (eL i hi).1, ?_⟩
  have tm : ∀ (W : ℚ) (c : ℕ) (z : ℝ) (v : ℕ), T.W c (z * SC) ≤ v * H →
      (W : ℝ) * T.V c z ≤ ((upN W * v : ℕ) : ℝ) * (H / (SC * SC)) := fun W c z v hv => by
    have a := mul_le_mul (upN_ge W) hv (W_nonneg h c (z * SC)) (Nat.cast_nonneg _)
    rw [Tab.V, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hS (by positivity)]
    push_cast
    nlinarith
  have hV : T.V A.k D = (T.P A.k 0 * SC : ℕ) * (H / (SC * SC)) := by
    rw [Tab.V, W_zero h _ (by positivity) d1, ← hH]; push_cast; field_simp
  set eu : ℕ → Edge := fun i => ⟨upN (Q.We i), A.e i, dnN (Q.U i)⟩ with heu
  set ev : ℕ → Edge := fun i => ⟨upN (Q.Wl i), A.l i, dnN (Q.V i)⟩ with hev
  set Y : ℝ := H / (SC * SC) with hY
  have hY0 : 0 < Y := by positivity
  have k6 : (∑ i ∈ range Q.u.size, (((eu i).w * lowVal T (eu i) : ℕ) : ℝ))
      + ∑ i ∈ range Q.v.size, (((ev i).w * lowVal T (ev i) : ℕ) : ℝ) < ((T.P A.k 0 * SC : ℕ) : ℝ) := by
    rw [← nat_range_sum Q.u.size fun i => (eu i).w * lowVal T (eu i),
      ← nat_range_sum Q.v.size fun i => (ev i).w * lowVal T (ev i), ← Nat.cast_add, Nat.cast_lt]
    rw [List.map_append, List.sum_append, earlyP, lastP, List.map_map, List.map_map] at k5
    exact k5
  have s1 : ∑ i ∈ range Q.u.size, (Q.We i : ℝ) * T.V (A.e i) (D * Q.U i)
      ≤ ∑ i ∈ range Q.u.size, (((eu i).w * lowVal T (eu i) : ℕ) : ℝ) * Y :=
    sum_le_sum fun i hi => tm (Q.We i) (A.e i) (D * Q.U i) (lowVal T (eu i)) (eE i (mem_range.1 hi)).2
  have s2 : ∑ i ∈ range Q.v.size, (Q.Wl i : ℝ) * T.V (A.l i) (lastD D D (Q.V i))
      ≤ ∑ i ∈ range Q.v.size, (((ev i).w * lowVal T (ev i) : ℕ) : ℝ) * Y :=
    sum_le_sum fun i hi => by
      rw [ld]
      exact tm (Q.Wl i) (A.l i) (D * Q.V i) (lowVal T (ev i)) (eL i (mem_range.1 hi)).2
  rw [← sum_mul] at s1 s2
  have s3 := mul_lt_mul_of_pos_right k6 hY0
  rw [add_mul] at s3
  rw [hV, load, hcap]
  exact lt_of_le_of_lt (add_le_add s1 s2) s3

end Rec
