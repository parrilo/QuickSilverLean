import LeanCertificates.Upper.Finish
import LeanCertificates.Upper.Sparse

/-!
# From rational data to certificates

`lhs - rhs` is written as a list of inner products of linear forms and a list of linear
coefficients. `certOk` checks that the linear part cancels, that the quadratic part is
nonnegative, and the variance payments. It yields `Cert` in every dimension.
-/

open scoped RealInnerProductSpace
open Finset Sparse

namespace Rec

/-- Rational geometry. -/
structure GQ where
  n : ℕ
  par : ℕ → ℕ
  h : ℕ → ℚ
  a : ℕ → ℚ
  w : ℕ → ℚ
  q : ℕ → ℚ
  H : ℕ → ℚ
  b : ℕ → ℚ
  r : ℕ → ℚ
  L : ℕ → ℚ
  y : ℕ → ℚ
  l : ℕ → ℚ

/-- Rational multipliers. -/
structure MQ where
  pi : ℕ → ℚ
  γ : ℕ → ℚ
  u : ℕ → ℚ
  U : List (ℕ × ℕ × ℚ)
  ν : ℕ → ℚ
  C : List (ℕ × ℕ × ℚ)
  Cm : ℕ → ℚ
  η : ℕ → ℚ
  M : ℕ → ℚ
  A₀ : ℕ → ℚ
  A : ℕ → ℚ
  B : ℕ → ℚ
  ρ : ℕ → ℚ
  diag : ℚ
  t₀ : ℚ

def GQ.geo (G : GQ) : Geo where
  n := G.n
  par := G.par
  h k := G.h k
  a k := G.a k
  w k := G.w k
  q k := G.q k
  H k := G.H k
  b k := G.b k
  r k := G.r k
  L k := G.L k
  y k := G.y k
  l k := G.l k

noncomputable def castL (L : List (ℕ × ℕ × ℚ)) : List (ℕ × ℕ × ℝ) :=
  L.map fun c => (c.1, c.2.1, (c.2.2 : ℝ))

noncomputable def MQ.mult (m : MQ) : Mult where
  pi k := m.pi k
  γ k := m.γ k
  u k := m.u k
  U := castL m.U
  ν k := m.ν k
  C := castL m.C
  Cm k := m.Cm k
  η k := m.η k
  M k := m.M k
  A₀ k := m.A₀ k
  A k := m.A k
  B k := m.B k
  ρ k := m.ρ k
  diag := m.diag
  t₀ := m.t₀

/-! ### Terms -/

abbrev Lin := List (ℚ × Atom)
abbrev Term := ℚ × Lin × Lin

section Terms
variable (G : GQ) (m : MQ)

def zq (i : ℕ) : Lin := [(1, .z i)]
def yq : Lin := [(1, .y)]
def svq (k : ℕ) : Lin := [(1, .z (G.par k)), (-G.h k, .g (G.par k))]
def stq (i : ℕ) : Lin := [(1, .z i), (-G.H i, .g i)]
def subq (X Y : Lin) : Lin := X ++ Y.map fun p => (-p.1, p.2)

def sqT (c : ℚ) (X : Lin) : List Term := [(c, X, X)]
def brT (c x : ℚ) (i : ℕ) : List Term := sqT (-(c * x ^ 2)) [(1, .g i)]
def cvT (c : ℚ) (k : ℕ) (P : Lin) : List Term :=
  sqT c (subq (svq G k) P) ++ sqT (-c) (subq (zq k) P)
def gapT (c : ℚ) (i : ℕ) (P : Lin) : List Term := [(-c, [(1, .g i)], subq P (zq i))]

abbrev Key := List (ℕ × ℚ)
def fk (i : ℕ) : ℕ := G.n + i
def brL (c x : ℚ) (i : ℕ) : Key := [(fk G i, 2 * c * x)]
def cvL (c : ℚ) (k key : ℕ) : Key := [(key, 2 * c * G.a k), (k, -c)]
def gapL (c : ℚ) (i key : ℕ) : Key := [(key, c), (fk G i, -c)]
def fyk : ℕ := 2 * G.n
def fmk : ℕ := 2 * G.n + 1

/-- Terms of the sum over `1, …, n - 1`. -/
def nodeT (k : ℕ) : List Term :=
  brT (G.w k) (G.h k) (G.par k)
  ++ cvT G (m.t₀ * G.w k) k yq ++ gapT (2 * (m.t₀ * G.w k) * G.h k) (G.par k) yq
  ++ sqT (m.γ k) [(1, .g k)] ++ sqT (-m.u k) (subq (svq G k) (zq k)) ++ cvT G (-m.ν k) k yq

def nodeL (k : ℕ) : Key :=
  (k, G.w k) :: brL G (G.w k) (G.h k) (G.par k)
  ++ cvL G (m.t₀ * G.w k) k (fyk G) ++ gapL G (2 * (m.t₀ * G.w k) * G.h k) (G.par k) (fyk G)
  ++ [(k, -m.pi k), (fk G k, 2 * m.pi k * G.a k), (fk G k, -(2 * m.u k * G.a k)), (k, m.u k)]
  ++ cvL G (-m.ν k) k (fyk G)

/-- Terms of the sum over all stops. -/
def stopT (i : ℕ) : List Term :=
  brT (G.q i) (G.H i) i ++ brT (G.r i) (G.L i) i
  ++ sqT (-(G.q i * m.A i)) (subq (stq G i) (zq (G.n - 1))) ++ sqT (-(G.q i * m.B i)) (stq G i)
  ++ sqT (G.q i * (m.A i - m.ρ i)) (zq (G.n - 1))
  ++ gapT (2 * m.t₀ * (G.q i * G.H i + G.r i * G.L i)) i yq
  ++ gapT (-m.Cm i) i [] ++ gapT (-m.η i) i yq

def stopL (i : ℕ) : Key :=
  brL G (G.q i) (G.H i) i ++ brL G (G.r i) (G.L i) i
  ++ [(fmk G, 2 * G.q i * (m.M i * G.b i - G.y i - m.B i * G.b i)),
      (fk G (G.n - 1), -(2 * G.q i * m.A i * G.b i))]
  ++ gapL G (2 * m.t₀ * (G.q i * G.H i + G.r i * G.L i)) i (fyk G)
  ++ gapL G (-m.Cm i) i (fmk G) ++ gapL G (-m.η i) i (fyk G)

def terms : List Term :=
  sqT m.diag yq ++ sqT (m.γ 0) [(1, .g 0)]
  ++ (List.range' 1 (G.n - 1)).flatMap (nodeT G m) ++ (List.range G.n).flatMap (stopT G m)
  ++ m.U.flatMap (fun c => cvT G (-c.2.2) c.1 (zq c.2.1))
  ++ m.C.flatMap (fun c => gapT (-c.2.2) c.2.1 (zq c.1))

def keys : Key :=
  (fk G 0, 2 * G.a 0)
  :: (List.range' 1 (G.n - 1)).flatMap (nodeL G m) ++ (List.range G.n).flatMap (stopL G m)
  ++ m.U.flatMap (fun c => cvL G (-c.2.2) c.1 (fk G c.2.1))
  ++ m.C.flatMap (fun c => gapL G (-c.2.2) c.2.1 (fk G c.1))

end Terms

/-! ### Their values -/

section Values
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def val (v : Atom → V) (X : Lin) : V := (X.map fun p => (p.1 : ℝ) • v p.2).sum

@[simp] theorem val_nil (v : Atom → V) : val v [] = 0 := rfl
@[simp] theorem val_cons (v : Atom → V) (p X) : val v (p :: X) = (p.1 : ℝ) • v p.2 + val v X := by
  simp [val]
@[simp] theorem val_append (v : Atom → V) (X Y) : val v (X ++ Y) = val v X + val v Y := by
  simp [val]

theorem val_subq (v : Atom → V) (X Y) : val v (subq X Y) = val v X - val v Y := by
  have : val v (Y.map fun p => (-p.1, p.2)) = - val v Y := by
    induction Y with
    | nil => simp
    | cons p Y ih => simp only [List.map_cons, val_cons, ih]; push_cast; rw [neg_smul, neg_add]
  rw [subq, val_append, this, sub_eq_add_neg]

noncomputable def tv (v : Atom → V) (t : Term) : ℝ := (t.1 : ℝ) * ⟪val v t.2.1, val v t.2.2⟫

noncomputable def tvs (v : Atom → V) (T : List Term) : ℝ := (T.map (tv v)).sum

@[simp] theorem tvs_append (v : Atom → V) (T T') : tvs v (T ++ T') = tvs v T + tvs v T' := by
  simp [tvs]

theorem tvs_flatMap {α : Type*} (v : Atom → V) (l : List α) (g : α → List Term) :
    tvs v (l.flatMap g) = (l.map fun a => tvs v (g a)).sum := by
  induction l with
  | nil => simp [tvs]
  | cons a l ih => simp [ih]

theorem tvs_sqT (v : Atom → V) (c X) : tvs v (sqT c X) = (c : ℝ) * ‖val v X‖ ^ 2 := by
  simp [tvs, sqT, tv]

/-- Values of the keys. -/
def kv (n : ℕ) (e f : ℕ → ℝ) (fy fm : ℝ) (k : ℕ) : ℝ :=
  if k < n then e k else if k < 2 * n then f (k - n) else if k = 2 * n then fy else fm

variable (G : GQ) (m : MQ) (e f : ℕ → ℝ) (fy fm : ℝ) (v : Atom → V)

theorem kv_e {k : ℕ} (h : k < G.n) : kv G.n e f fy fm k = e k := ite_eq_left h
theorem kv_f {k : ℕ} (h : k < G.n) : kv G.n e f fy fm (fk G k) = f k := by
  rw [kv, fk, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
theorem kv_y : kv G.n e f fy fm (fyk G) = fy := by
  rw [kv, fyk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
theorem kv_m : kv G.n e f fy fm (fmk G) = fm := by
  rw [kv, fmk, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

local notation "Ψ" => ev (kv G.n e f fy fm)

theorem br_val (c x : ℚ) {i : ℕ} (hi : i < G.n) :
    tvs v (brT c x i) + Ψ (brL G c x i) = (c : ℝ) * br f v (x : ℝ) i := by
  rw [brT, tvs_sqT]
  simp only [brL, ev_cons, ev_nil, kv_f G e f fy fm hi, br, val_cons, val_nil, Rat.cast_one,
    one_smul, add_zero]
  push_cast; ring

theorem sv_val (k : ℕ) : val v (svq G k) = sv G.geo v k := by
  simp only [svq, val_cons, val_nil, add_zero, Rat.cast_one, one_smul, Rat.cast_neg, neg_smul,
    ← sub_eq_add_neg]
  rfl

theorem z_val (k : ℕ) : val v (zq k) = v (.z k) := by simp [zq]
theorem y_val : val v yq = v .y := by simp [yq]

theorem cv_val (c : ℚ) {k key : ℕ} (hk : k < G.n) (P : Lin) :
    tvs v (cvT G c k P) + Ψ (cvL G c k key)
      = (c : ℝ) * cv G.geo e v k (kv G.n e f fy fm key) (val v P) := by
  rw [cvT, tvs_append, tvs_sqT, tvs_sqT, val_subq, val_subq, sv_val, z_val]
  simp only [cvL, ev_cons, ev_nil, kv_e G e f fy fm hk, cv]
  have : G.geo.a k = (G.a k : ℝ) := rfl
  rw [this]; push_cast; ring

theorem gap_val (c : ℚ) {i key : ℕ} (hi : i < G.n) (P : Lin) :
    tvs v (gapT c i P) + Ψ (gapL G c i key)
      = (c : ℝ) * gap f v i (kv G.n e f fy fm key) (val v P) := by
  simp only [gapT, tvs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tv, val_subq,
    z_val, val_cons, val_nil, Rat.cast_one, one_smul, gapL, ev_cons, ev_nil,
    kv_f G e f fy fm hi, gap, add_zero, Rat.cast_neg]
  ring

theorem sum_flat {α : Type*} (l : List α) (T : α → List Term) (K : α → Key) (g : α → ℝ)
    (h : ∀ a ∈ l, tvs v (T a) + Ψ (K a) = g a) :
    tvs v (l.flatMap T) + Ψ (l.flatMap K) = (l.map g).sum := by
  rw [tvs_flatMap, ev_flatMap, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left h)

/-- Index bounds of the data. -/
def boundsOk : Bool :=
  decide (0 < G.n) && (List.range G.n).all (fun k => decide (G.par k < G.n))
  && m.U.all (fun c => decide (c.1 < G.n ∧ c.2.1 < G.n))
  && m.C.all (fun c => decide (c.1 < G.n ∧ c.2.1 < G.n))

theorem total_val (hB : boundsOk G m = true) :
    tvs v (terms G m) + Ψ (keys G m)
      = lhs G.geo m.mult e f fy fm v - rhs G.geo m.mult e f fy fm v := by
  simp only [boundsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hB
  obtain ⟨⟨⟨hn, hp⟩, hU⟩, hC⟩ := hB
  have kf := fun {k} => kv_f G e f fy fm (k := k)
  have ke := fun {k} => kv_e G e f fy fm (k := k)
  have ky := kv_y G e f fy fm
  have km := kv_m G e f fy fm
  have hN : G.n - 1 < G.n := by omega
  -- sum over calls
  have s1 := sum_flat G e f fy fm v (List.range' 1 (G.n - 1)) (nodeT G m) (nodeL G m)
    (fun k => G.w k * (e k + br f v (G.h k) (G.par k))
      + m.t₀ * (G.w k * (cv G.geo e v k fy (v .y) + 2 * G.h k * gap f v (G.par k) fy (v .y)))
      - (m.pi k * (e k - 2 * G.a k * f k) - m.γ k * ‖v (.g k)‖ ^ 2
        + m.u k * (2 * G.a k * f k + ‖sv G.geo v k - v (.z k)‖ ^ 2 - e k))
      - m.ν k * cv G.geo e v k fy (v .y)) (by
    intro k hk
    have hk' : k < G.n := by rw [List.mem_range'_1] at hk; omega
    have a1 := br_val G e f fy fm v (G.w k) (G.h k) (hp k hk')
    have a2 := cv_val G e f fy fm v (m.t₀ * G.w k) (key := fyk G) hk' yq
    have a3 := gap_val G e f fy fm v (2 * (m.t₀ * G.w k) * G.h k) (key := fyk G) (hp k hk') yq
    have a4 := cv_val G e f fy fm v (-m.ν k) (key := fyk G) hk' yq
    rw [ky, y_val] at a2 a3 a4
    simp only [nodeT, nodeL, tvs_append, ev_append, List.cons_append, ev_cons, ev_nil, ke hk',
      kf hk', tvs_sqT, val_subq, sv_val, z_val, val_cons, val_nil, Rat.cast_one, one_smul,
      add_zero]
    push_cast at a1 a2 a3 a4 ⊢
    linear_combination a1 + a2 + a3 + a4)
  have s2 := sum_flat G e f fy fm v (List.range G.n) (stopT G m) (stopL G m)
    (fun i => (G.q i * br f v (G.H i) i + G.r i * br f v (G.L i) i)
      + G.q i * (2 * (m.M i * G.b i - G.y i) * fm
        - m.A i * (2 * G.b i * f (G.n - 1) + ‖v (.z i) - (G.H i : ℝ) • v (.g i) - v (.z (G.n - 1))‖ ^ 2)
        - m.B i * (2 * G.b i * fm + ‖v (.z i) - (G.H i : ℝ) • v (.g i)‖ ^ 2)
        + (m.A i - m.ρ i) * ‖v (.z (G.n - 1))‖ ^ 2)
      + m.t₀ * (2 * (G.q i * G.H i + G.r i * G.L i) * gap f v i fy (v .y))
      - m.Cm i * gap f v i fm 0 - m.η i * gap f v i fy (v .y)) (by
    intro i hi
    have hi := List.mem_range.1 hi
    have a1 := br_val G e f fy fm v (G.q i) (G.H i) hi
    have a2 := br_val G e f fy fm v (G.r i) (G.L i) hi
    have a3 := gap_val G e f fy fm v (2 * m.t₀ * (G.q i * G.H i + G.r i * G.L i)) (key := fyk G)
      hi yq
    have a4 := gap_val G e f fy fm v (-m.Cm i) (key := fmk G) hi []
    have a5 := gap_val G e f fy fm v (-m.η i) (key := fyk G) hi yq
    rw [ky, y_val] at a3 a5
    rw [km, val_nil] at a4
    have hs : val v (stq G i) = v (.z i) - (G.H i : ℝ) • v (.g i) := by
      simp only [stq, val_cons, val_nil, add_zero, Rat.cast_one, one_smul, Rat.cast_neg, neg_smul,
        ← sub_eq_add_neg]
    simp only [stopT, stopL, tvs_append, ev_append, ev_cons, ev_nil, kf hN, km, tvs_sqT, val_subq,
      z_val, hs]
    push_cast at a1 a2 a3 a4 a5 ⊢
    linear_combination a1 + a2 + a3 + a4 + a5)
  have s3 := sum_flat G e f fy fm v m.U (fun c => cvT G (-c.2.2) c.1 (zq c.2.1))
    (fun c => cvL G (-c.2.2) c.1 (fk G c.2.1))
    (fun c => -((c.2.2 : ℝ) * cv G.geo e v c.1 (f c.2.1) (v (.z c.2.1)))) (by
    intro c hc
    have := hU c hc
    rw [cv_val G e f fy fm v _ this.1, kf this.2, z_val]; push_cast; ring)
  have s4 := sum_flat G e f fy fm v m.C (fun c => gapT (-c.2.2) c.2.1 (zq c.1))
    (fun c => gapL G (-c.2.2) c.2.1 (fk G c.1))
    (fun c => -((c.2.2 : ℝ) * gap f v c.2.1 (f c.1) (v (.z c.1)))) (by
    intro c hc
    have := hC c hc
    rw [gap_val G e f fy fm v _ this.2, kf this.1, z_val]; push_cast; ring)
  have neg : ∀ {α : Type} (l : List α) (g : α → ℝ), (l.map fun a => -g a).sum = -(l.map g).sum :=
    fun l g => by induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
  rw [neg] at s3 s4
  have t1 : ∀ g : ℕ → ℝ, ((List.range' 1 (G.n - 1)).map g).sum = ∑ k ∈ Ico 1 G.n, g k :=
    fun _ => rfl
  have t2 : ∀ g : ℕ → ℝ, ((List.range G.n).map g).sum = ∑ k ∈ range G.n, g k := fun _ => rfl
  rw [t1] at s1
  rw [t2] at s2
  have l3 : ((castL m.U).map fun c => c.2.2 * cv G.geo e v c.1 (f c.2.1) (v (.z c.2.1))).sum
      = (m.U.map fun c => (c.2.2 : ℝ) * cv G.geo e v c.1 (f c.2.1) (v (.z c.2.1))).sum := by
    rw [castL, List.map_map]; rfl
  have l4 : ((castL m.C).map fun c => c.2.2 * gap f v c.2.1 (f c.1) (v (.z c.1))).sum
      = (m.C.map fun c => (c.2.2 : ℝ) * gap f v c.2.1 (f c.1) (v (.z c.1))).sum := by
    rw [castL, List.map_map]; rfl
  simp only [terms, keys, tvs_append, ev_append, List.cons_append, ev_cons, kf hn, tvs_sqT, y_val,
    val_cons, val_nil, Rat.cast_one, one_smul, add_zero]
  set D := G.geo with hD
  set M := m.mult with hM
  have e1 : ∑ k ∈ Ico 1 G.n, ((G.w k : ℝ) * (e k + br f v (G.h k) (G.par k))
      + m.t₀ * (G.w k * (cv D e v k fy (v .y) + 2 * G.h k * gap f v (G.par k) fy (v .y)))
      - (m.pi k * (e k - 2 * G.a k * f k) - m.γ k * ‖v (.g k)‖ ^ 2
        + m.u k * (2 * G.a k * f k + ‖sv D v k - v (.z k)‖ ^ 2 - e k))
      - m.ν k * cv D e v k fy (v .y))
      = (∑ k ∈ Ico 1 D.n, D.w k * (e k + br f v (D.h k) (D.par k)))
        + M.t₀ * (∑ k ∈ Ico 1 D.n, D.w k * (cv D e v k fy (v .y)
          + 2 * D.h k * gap f v (D.par k) fy (v .y)))
        - (∑ k ∈ Ico 1 D.n, (M.pi k * (e k - 2 * D.a k * f k) - M.γ k * ‖v (.g k)‖ ^ 2
          + M.u k * (2 * D.a k * f k + ‖sv D v k - v (.z k)‖ ^ 2 - e k)))
        - ∑ k ∈ Ico 1 D.n, M.ν k * cv D e v k fy (v .y) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]; rfl
  have e2 : ∑ i ∈ range G.n, ((G.q i * br f v (G.H i) i + G.r i * br f v (G.L i) i)
      + G.q i * (2 * (m.M i * G.b i - G.y i) * fm
        - m.A i * (2 * G.b i * f (G.n - 1) + ‖v (.z i) - (G.H i : ℝ) • v (.g i) - v (.z (G.n - 1))‖ ^ 2)
        - m.B i * (2 * G.b i * fm + ‖v (.z i) - (G.H i : ℝ) • v (.g i)‖ ^ 2)
        + (m.A i - m.ρ i) * ‖v (.z (G.n - 1))‖ ^ 2)
      + m.t₀ * (2 * (G.q i * G.H i + G.r i * G.L i) * gap f v i fy (v .y))
      - m.Cm i * gap f v i fm 0 - m.η i * gap f v i fy (v .y))
      = (∑ i ∈ range D.n, (D.q i * br f v (D.H i) i + D.r i * br f v (D.L i) i))
        + (∑ i ∈ range D.n, D.q i * (2 * (M.M i * D.b i - D.y i) * fm
          - M.A i * (2 * D.b i * f (D.n - 1) + ‖v (.z i) - D.H i • v (.g i) - v (.z (D.n - 1))‖ ^ 2)
          - M.B i * (2 * D.b i * fm + ‖v (.z i) - D.H i • v (.g i)‖ ^ 2)
          + (M.A i - M.ρ i) * ‖v (.z (D.n - 1))‖ ^ 2))
        + M.t₀ * (∑ i ∈ range D.n, 2 * (D.q i * D.H i + D.r i * D.L i) * gap f v i fy (v .y))
        - (∑ i ∈ range D.n, M.Cm i * gap f v i fm 0)
        - ∑ i ∈ range D.n, M.η i * gap f v i fy (v .y) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]; rfl
  rw [e1] at s1
  rw [e2] at s2
  have hU' : M.U = castL m.U := rfl
  have hC' : M.C = castL m.C := rfl
  have c1 : D.a 0 = (G.a 0 : ℝ) := rfl
  have c2 : M.γ 0 = (m.γ 0 : ℝ) := rfl
  have c3 : M.diag = (m.diag : ℝ) := rfl
  simp only [lhs, rhs, hU', hC', l3, l4, c1, c2, c3]
  push_cast
  linear_combination s1 + s2 + s3 + s4

end Values

end Rec
