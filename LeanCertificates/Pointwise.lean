import LeanCertificates.Laplacian

/-!
# The pointwise join certificate

A finite tree has internal nodes `0..n-1` and one terminal node `n+i` after each stop `i`.
For every realization of all nodes, the primitive averaged over stops dominates a nonnegative
combination of the node primitives. The proof first merges the terminal positions into their
weighted mean `y`. What remains is a polynomial identity between two explicit expressions in
energies, function values and inner products, verified by normalizing exact rational data.
-/

open scoped RealInnerProductSpace
open Finset

namespace Cert

/-! ### Polynomials in energies, values and inner products -/

inductive Key
  | E (k : ℕ)
  | F (k : ℕ)
  | D (i j : ℕ)
  deriving DecidableEq

abbrev Poly := List (ℚ × Key)
abbrev Lin := List (ℚ × ℕ)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Values of the atoms. -/
structure Val (V : Type*) where
  e : ℕ → ℝ
  f : ℕ → ℝ
  v : ℕ → V

def Val.key (w : Val V) : Key → ℝ
  | .E k => w.e k
  | .F k => w.f k
  | .D i j => ⟪w.v i, w.v j⟫

def Val.poly (w : Val V) (p : Poly) : ℝ := (p.map fun t => (t.1 : ℝ) * w.key t.2).sum
def Val.lin (w : Val V) (l : Lin) : V := (l.map fun t => (t.1 : ℝ) • w.v t.2).sum

def smul (c : ℚ) (p : Poly) : Poly := p.map fun t => (c * t.1, t.2)
def dkey (i j : ℕ) : Key := if i ≤ j then .D i j else .D j i
def dot (l m : Lin) : Poly := l.flatMap fun s => m.map fun t => (s.1 * t.1, dkey s.2 t.2)

@[simp] theorem poly_nil (w : Val V) : w.poly [] = 0 := rfl
@[simp] theorem poly_cons (w : Val V) (t p) : w.poly (t :: p) = t.1 * w.key t.2 + w.poly p := by
  simp [Val.poly]
@[simp] theorem poly_append (w : Val V) (p r) : w.poly (p ++ r) = w.poly p + w.poly r := by
  simp [Val.poly]
@[simp] theorem poly_smul (w : Val V) (c p) : w.poly (smul c p) = c * w.poly p := by
  induction p with
  | nil => simp [smul]
  | cons t p ih =>
    simp only [smul, List.map_cons, poly_cons] at ih ⊢
    rw [ih]; push_cast; ring
theorem poly_flatMap (w : Val V) {ι} (l : List ι) (p : ι → Poly) :
    w.poly (l.flatMap p) = (l.map fun i => w.poly (p i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]
@[simp] theorem lin_nil (w : Val V) : w.lin [] = 0 := rfl
@[simp] theorem lin_cons (w : Val V) (t l) : w.lin (t :: l) = (t.1 : ℝ) • w.v t.2 + w.lin l := by
  simp [Val.lin]

theorem key_dkey (w : Val V) (i j) : w.key (dkey i j) = ⟪w.v i, w.v j⟫ := by
  unfold dkey; split_ifs
  · rfl
  · exact real_inner_comm _ _

@[simp] theorem poly_dot (w : Val V) (l m) : w.poly (dot l m) = ⟪w.lin l, w.lin m⟫ := by
  have h1 : ∀ (s : ℚ × ℕ) (m : Lin), w.poly (m.map fun t => (s.1 * t.1, dkey s.2 t.2))
      = (s.1 : ℝ) * ⟪w.v s.2, w.lin m⟫ := by
    intro s m
    induction m with
    | nil => simp
    | cons t m ih =>
      simp only [List.map_cons, poly_cons, ih, lin_cons, key_dkey, inner_add_right,
        inner_smul_right]
      push_cast; ring
  induction l with
  | nil => simp [dot]
  | cons s l ih =>
    simp only [dot, List.flatMap_cons, poly_append] at ih ⊢
    rw [ih, h1, lin_cons, inner_add_left, inner_smul_left]
    simp

/-! ### Deciding that a polynomial vanishes -/

def Key.code : Key → ℕ × ℕ × ℕ
  | .E k => (0, k, 0)
  | .F k => (1, k, 0)
  | .D i j => (2, i, j)

def Key.le (a b : Key) : Bool :=
  let x := a.code; let y := b.code
  x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))

/-- Add up runs of equal keys and require each run to cancel. -/
def runs : Key → ℚ → Poly → Bool
  | _, acc, [] => decide (acc = 0)
  | k, acc, (c, k') :: p =>
    if k' = k then runs k (acc + c) p else decide (acc = 0) && runs k' c p

def isZero (p : Poly) : Bool :=
  match p.mergeSort fun s t => s.2.le t.2 with
  | [] => true
  | (c, k) :: r => runs k c r

theorem runs_sound (w : Val V) (k : Key) (acc : ℚ) (p : Poly) (h : runs k acc p = true) :
    (acc : ℝ) * w.key k + w.poly p = 0 := by
  induction p generalizing k acc with
  | nil => simp only [runs, decide_eq_true_eq] at h; simp [h]
  | cons t p ih =>
    obtain ⟨c, k'⟩ := t
    simp only [runs] at h
    split_ifs at h with hk
    · have := ih k (acc + c) h
      subst hk
      push_cast at this
      simp only [poly_cons]; linarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := ih k' c h.2
      simp only [poly_cons, h.1]; push_cast; linarith

theorem isZero_sound (w : Val V) (p : Poly) (h : isZero p = true) : w.poly p = 0 := by
  have hp := List.mergeSort_perm p fun s t => s.2.le t.2
  have e : w.poly p = w.poly (p.mergeSort fun s t => s.2.le t.2) :=
    ((hp.map _).sum_eq).symm
  rw [e]
  unfold isZero at h
  split at h
  · rename_i h1; rw [h1]; rfl
  · rename_i c k r h1
    rw [h1, poly_cons]
    exact runs_sound w k c r h

/-! ### Signed Laplacians of vectors -/

/-- `∑ w_j/2^96 ‖p - p_j‖²` as a polynomial, points being scaled atoms `v_j / s_j`. -/
def starPoly (sc : ℕ → ℚ) (i : ℕ) : List ℤ → List ℕ → Poly
  | a :: w, j :: vs =>
    let l : Lin := [(1 / sc i, i), (-(1 / sc j), j)]
    (if a = 0 then [] else smul (a / 2 ^ 96) (dot l l)) ++ starPoly sc i w vs
  | _, _ => []

def formPoly (sc : ℕ → ℚ) : Laplacian.Tri → List ℕ → Poly
  | w :: R, i :: vs => starPoly sc i w vs ++ formPoly sc R vs
  | _, _ => []

theorem starPoly_eq {m : ℕ} (w : Val (EuclideanSpace ℝ (Fin m))) (sc i) (l : List ℤ)
    (vs : List ℕ) : w.poly (starPoly sc i l vs) = (1 / 2 ^ 96) * ∑ c : Fin m,
      Laplacian.star l ((1 / sc i : ℝ) * w.v i c) (vs.map fun j => (1 / sc j : ℝ) * w.v j c) := by
  induction l generalizing vs with
  | nil => cases vs <;> simp [starPoly, Laplacian.star]
  | cons a l ih =>
    cases vs with
    | nil => simp [starPoly, Laplacian.star]
    | cons j vs =>
      simp only [starPoly, poly_append, ih, List.map_cons, Laplacian.star, sum_add_distrib,
        mul_add]
      refine congrArg₂ (· + ·) ?_ rfl
      split_ifs with h
      · simp [h]
      · rw [poly_smul, poly_dot, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq,
          ← mul_sum]
        have : ∀ c : Fin m, ‖(w.lin [(1 / sc i, i), (-(1 / sc j), j)]) c‖ ^ 2
            = ((1 / sc i : ℝ) * w.v i c - (1 / sc j : ℝ) * w.v j c) ^ 2 := by
          intro c
          simp only [lin_cons, lin_nil, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Real.norm_eq_abs, sq_abs]
          push_cast; ring
        simp only [this]
        push_cast; ring

theorem formPoly_nonneg {m : ℕ} (w : Val (EuclideanSpace ℝ (Fin m))) (sc) (R : Laplacian.Tri)
    (vs : List ℕ) (hl : vs.length = R.length) (h : Laplacian.check R = true) :
    0 ≤ w.poly (formPoly sc R vs) := by
  have key : ∀ (R : Laplacian.Tri) (vs : List ℕ), w.poly (formPoly sc R vs)
      = (1 / 2 ^ 96) * ∑ c : Fin m,
        Laplacian.form R (vs.map fun j => (1 / sc j : ℝ) * w.v j c) := by
    intro R
    induction R with
    | nil => intro vs; cases vs <;> simp [formPoly, Laplacian.form]
    | cons l R ih =>
      intro vs
      cases vs with
      | nil => simp [formPoly, Laplacian.form]
      | cons i vs =>
        simp only [formPoly, poly_append, starPoly_eq, ih, List.map_cons, Laplacian.form,
          sum_add_distrib, mul_add]
  rw [key]
  exact mul_nonneg (by positivity) (sum_nonneg fun c _ =>
    Laplacian.check_sound R h _ (by simpa using hl))

/-! ### The certificate data -/

/-- Tree, law and multipliers. Node `n+i` is the terminal node after stop `i`. The atoms are
`v k = z_k - y` and `v (n+k) = ∇f(z_k)` for `k < n`; `F n` is the value at `y`. -/
structure Data where
  n : ℕ
  par : ℕ → ℕ
  h : ℕ → ℚ
  a : ℕ → ℚ
  q : ℕ → ℚ
  pi : ℕ → ℚ
  X : ℚ
  sc : ℕ → ℚ
  tails : ℕ → List ℕ
  U : List (ℕ × ℕ × ℚ)
  C : List (ℕ × ℕ × ℚ)
  eps : List (ℕ × ℕ × ℚ)
  verts : List ℕ
  tri : Laplacian.Tri

namespace Data
variable (D : Data)

/-- Terminal multipliers of the comparisons with the last internal node and with `y`. -/
def A (i : ℕ) : ℚ := (D.q i / D.a (D.n + i) - D.q i) / D.X
def B (i : ℕ) : ℚ := D.q i / D.a (D.n + i) ^ 2 - D.q i - D.A i

/-- The step into node `c`: `2 h F(z) - h² ‖∇f(z)‖²` at the parent. -/
def stepPoly (c : ℕ) : Poly :=
  [(2 * D.h c, .F (D.par c)), (-(D.h c) ^ 2, .D (D.n + D.par c) (D.n + D.par c))]

/-- Position of internal node `j`, or `y` for `j = n`. -/
def pos (j : ℕ) : Lin := if j < D.n then [(1, j)] else []
def neg (l : Lin) : Lin := l.map fun t => (-t.1, t.2)
/-- Start of the block at node `c`. -/
def start (c : ℕ) : Lin := [(1, D.par c), (-(D.h c), D.n + D.par c)]

def stopPoly (i : ℕ) : Poly :=
  let u := D.start (D.n + i)
  let l := u ++ neg (D.pos (D.n - 1))
  smul (D.q i) ((1, .E 0) :: ((D.tails i).flatMap fun c => (1, .E c) :: D.stepPoly c)
    ++ D.stepPoly (D.n + i))
  ++ [(2 * D.A i * D.X - 2 * D.a (D.n + i) * D.B i, .F D.n),
      (-2 * D.a (D.n + i) * D.A i, .F (D.n - 1))]
  ++ smul (D.A i) (dot (D.pos (D.n - 1)) (D.pos (D.n - 1)))
  ++ smul (-(D.A i)) (dot l l) ++ smul (-(D.B i)) (dot u u)

def nodePoly (k : ℕ) : Poly :=
  smul (-(D.pi k)) [(1, .E k), (-2 * D.a k, .F k), (-(D.a k) ^ 2, .D (D.n + k) (D.n + k))]

def lhs : Poly := (List.range D.n).flatMap D.stopPoly ++ (List.range D.n).flatMap D.nodePoly

def uPoly (t : ℕ × ℕ × ℚ) : Poly :=
  let l := D.start t.1 ++ neg (D.pos t.2.1)
  let m := D.pos t.1 ++ neg (D.pos t.2.1)
  smul t.2.2 ([(2 * D.a t.1, .F t.2.1), (-1, .E t.1)] ++ dot l l ++ smul (-1) (dot m m))

def cPoly (t : ℕ × ℕ × ℚ) : Poly :=
  smul (2 * t.2.2) ([(1, .F t.1), (-1, .F t.2.1)]
    ++ smul (-1) (dot [(1, D.n + t.2.1)] (D.pos t.1 ++ neg (D.pos t.2.1))))

def epsPoly (t : ℕ × ℕ × ℚ) : Poly :=
  let l : Lin := [(1 / D.sc t.1, t.1), (-(1 / D.sc t.2.1), t.2.1)]
  smul t.2.2 (dot l l)

def rhs : Poly := D.U.flatMap D.uPoly ++ D.C.flatMap D.cPoly ++ D.eps.flatMap D.epsPoly
  ++ formPoly D.sc D.tri D.verts

/-- Consecutive nodes of a path are parent and child. -/
def chain (c : ℕ) : List ℕ → Bool
  | [] => true
  | d :: l => decide (D.par d = c ∧ c < d ∧ d < 2 * D.n) && chain d l

/-- All finite checks on the certificate. -/
def ok : Bool :=
  decide (0 < D.n ∧ 0 < D.X)
  && (List.range D.n).all (fun i => D.chain 0 (D.tails i ++ [D.n + i]))
  && (List.range D.n).all (fun i => decide (D.par (D.n + i) = i))
  && (List.range D.n).all (fun i => decide (i = 0 ∨ (D.par i < i ∧ i ∈ D.tails i)))
  && (List.range D.n).all (fun i => decide (0 < D.q i ∧ 0 < D.a (D.n + i) ∧ 0 < D.A i
      ∧ 0 ≤ D.B i ∧ 0 ≤ D.pi i))
  && D.U.all (fun t => decide (0 < t.1 ∧ t.1 < D.n ∧ t.2.1 < D.n ∧ 0 ≤ t.2.2))
  && D.C.all (fun t => decide (t.1 ≤ D.n ∧ t.2.1 < D.n ∧ 0 ≤ t.2.2))
  && D.eps.all (fun t => decide (0 ≤ t.2.2))
  && decide (D.verts.length = D.tri.length)
  && Laplacian.check D.tri
  && isZero (D.lhs ++ smul (-1) D.rhs)

end Data

/-! ### One realization of the tree -/

/-- Endpoints, energies, and a function with supporting hyperplanes, normalized to mass one. -/
structure Real (D : Data) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  F : V → ℝ
  G : V → V
  z : ℕ → V
  e : ℕ → ℝ
  support : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y
  upper : ∀ k, 0 < k → k < 2 * D.n → ∀ y, 0 ≤ 2 * (D.a k : ℝ) * F y - e k
    + ‖z (D.par k) - (D.h k : ℝ) • G (z (D.par k)) - y‖ ^ 2 - ‖z k - y‖ ^ 2

namespace Real
variable {D : Data} (R : Real D V)

/-- Value of the step into node `c`. -/
def step (c : ℕ) : ℝ :=
  2 * (D.h c : ℝ) * R.F (R.z (D.par c)) - (D.h c : ℝ) ^ 2 * ‖R.G (R.z (D.par c))‖ ^ 2

/-- Primitive of node `k` at its relative mass. -/
def node (k : ℕ) : ℝ :=
  R.e k - 2 * (D.a k : ℝ) * R.F (R.z k) - (D.a k : ℝ) ^ 2 * ‖R.G (R.z k)‖ ^ 2

/-- Primitive of the whole word that ends at stop `i`. -/
def word (i : ℕ) : ℝ :=
  R.e 0 + ((D.tails i).map fun c => R.e c + R.step c).sum + R.step (D.n + i) + R.e (D.n + i)
    - 2 * R.F (R.z (D.n + i)) - ‖R.G (R.z (D.n + i))‖ ^ 2

/-- Weighted mean of the terminal endpoints. -/
noncomputable def y : V :=
  (1 / ∑ i ∈ range D.n, (D.A i : ℝ)) • ∑ i ∈ range D.n, (D.A i : ℝ) • R.z (D.n + i)

noncomputable def val : Val V where
  e := R.e
  f := fun k => if k < D.n then R.F (R.z k) else R.F R.y
  v := fun k => if k < D.n then R.z k - R.y else R.G (R.z (k - D.n))

theorem lin_pos (j : ℕ) : R.val.lin (D.pos j) = if j < D.n then R.z j - R.y else 0 := by
  unfold Data.pos; split_ifs with h <;> simp [val, h]

theorem lin_append (w : Val V) (l m : Lin) : w.lin (l ++ m) = w.lin l + w.lin m := by
  simp [Val.lin]

theorem lin_neg (w : Val V) (l : Lin) : w.lin (Data.neg l) = -w.lin l := by
  induction l with
  | nil => simp [Data.neg]
  | cons t l ih =>
    simp only [Data.neg, List.map_cons, lin_cons] at ih ⊢
    rw [ih]; push_cast; rw [neg_smul, neg_add]

theorem lin_start (c : ℕ) (h : D.par c < D.n) : R.val.lin (D.start c)
    = R.z (D.par c) - (D.h c : ℝ) • R.G (R.z (D.par c)) - R.y := by
  simp only [Data.start, lin_cons, lin_nil, val, h, ite_true, add_zero]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  push_cast
  rw [one_smul, neg_smul]; abel

theorem poly_step (c : ℕ) (h : D.par c < D.n) : R.val.poly (D.stepPoly c) = R.step c := by
  have h1 : ¬ D.n + D.par c < D.n := by omega
  simp only [Data.stepPoly, poly_cons, poly_nil, Val.key, val, h, h1, ite_true, ite_false,
    Nat.add_sub_cancel_left, real_inner_self_eq_norm_sq, step]
  push_cast; ring

theorem poly_node (k : ℕ) (h : k < D.n) : R.val.poly (D.nodePoly k)
    = -((D.pi k : ℝ) * R.node k) := by
  have h1 : ¬ D.n + k < D.n := by omega
  simp only [Data.nodePoly, poly_smul, poly_cons, poly_nil, Val.key, val, h, h1, ite_true,
    ite_false, Nat.add_sub_cancel_left, real_inner_self_eq_norm_sq, node]
  push_cast; ring

theorem uPoly_nonneg (t : ℕ × ℕ × ℚ) (h0 : 0 < t.1) (h1 : t.1 < D.n) (h2 : t.2.1 < D.n)
    (hp : D.par t.1 < D.n) (h3 : 0 ≤ t.2.2) : 0 ≤ R.val.poly (D.uPoly t) := by
  obtain ⟨k, j, c⟩ := t
  dsimp only at *
  have h := R.upper k h0 (by omega) (R.z j)
  simp only [Data.uPoly, poly_smul, poly_append, poly_cons, poly_nil, poly_dot, lin_append,
    lin_neg, lin_pos, lin_start R k hp, h1, h2, ite_true, real_inner_self_eq_norm_sq, Val.key]
  have e1 : R.val.f j = R.F (R.z j) := by simp [val, h2]
  have e2 : R.z (D.par k) - (D.h k : ℝ) • R.G (R.z (D.par k)) - R.y + -(R.z j - R.y)
      = R.z (D.par k) - (D.h k : ℝ) • R.G (R.z (D.par k)) - R.z j := by abel
  have e3 : R.z k - R.y + -(R.z j - R.y) = R.z k - R.z j := by abel
  rw [e1, e2, e3]
  refine mul_nonneg (by exact_mod_cast h3) ?_
  have e4 : R.val.e k = R.e k := rfl
  rw [e4]
  push_cast
  linarith

theorem cPoly_nonneg (t : ℕ × ℕ × ℚ) (h1 : t.1 ≤ D.n) (h2 : t.2.1 < D.n) (h3 : 0 ≤ t.2.2) :
    0 ≤ R.val.poly (D.cPoly t) := by
  obtain ⟨j, i, c⟩ := t
  dsimp only at *
  have h4 : ¬ D.n + i < D.n := by omega
  have ev : R.val.lin [(1, D.n + i)] = R.G (R.z i) := by simp [val, h4]
  have e1 : R.val.f i = R.F (R.z i) := by simp [val, h2]
  simp only [Data.cPoly, poly_smul, poly_append, poly_cons, poly_nil, poly_dot, lin_append,
    lin_neg, lin_pos, h2, ite_true, Val.key, ev, e1]
  refine mul_nonneg (by have : (0 : ℝ) ≤ c := by exact_mod_cast h3
                        push_cast; linarith) ?_
  by_cases hj : j < D.n
  · have h := R.support (R.z i) (R.z j)
    have e2 : R.val.f j = R.F (R.z j) := by simp [val, hj]
    rw [ite_eq_left hj, e2, show R.z j - R.y + -(R.z i - R.y) = R.z j - R.z i by abel]
    push_cast; linarith
  · have h := R.support (R.z i) R.y
    have e2 : R.val.f j = R.F R.y := by simp [val, hj]
    rw [ite_eq_right hj, e2, show 0 + -(R.z i - R.y) = R.y - R.z i by abel]
    push_cast; linarith

/-- Discarding the spread of the terminal positions at one stop. -/
theorem stop_ineq (i : ℕ) (hi : i < D.n) (hX : 0 < D.X) (hb : 0 < D.a (D.n + i))
    (hA : 0 ≤ D.A i) (hB : 0 ≤ D.B i) (hp : D.par (D.n + i) = i) :
    (D.q i : ℝ) * (R.e (D.n + i) - 2 * R.F (R.z (D.n + i)) - ‖R.G (R.z (D.n + i))‖ ^ 2)
      - (D.q i / D.a (D.n + i) ^ 2 : ℝ) * R.node (D.n + i)
    ≥ 2 * D.A i * D.X * R.F (R.z (D.n + i))
      - 2 * D.a (D.n + i) * D.A i * R.F (R.z (D.n - 1)) - 2 * D.a (D.n + i) * D.B i * R.F R.y
      + D.A i * ‖R.z (D.n + i) - R.z (D.n - 1)‖ ^ 2
      - D.A i * ‖R.z i - (D.h (D.n + i) : ℝ) • R.G (R.z i) - R.z (D.n - 1)‖ ^ 2
      - D.B i * ‖R.z i - (D.h (D.n + i) : ℝ) • R.G (R.z i) - R.y‖ ^ 2 := by
  have u1 := R.upper (D.n + i) (by omega) (by omega) (R.z (D.n - 1))
  have u2 := R.upper (D.n + i) (by omega) (by omega) R.y
  rw [hp] at u1 u2
  have hA' : (0 : ℝ) ≤ D.A i := by exact_mod_cast hA
  have hB' : (0 : ℝ) ≤ D.B i := by exact_mod_cast hB
  have hb' : (0 : ℝ) < D.a (D.n + i) := by exact_mod_cast hb
  have hX' : (0 : ℝ) < D.X := by exact_mod_cast hX
  have q1 := mul_nonneg hA' u1
  have q2 := mul_nonneg hB' u2
  have q3 := mul_nonneg hB' (sq_nonneg ‖R.z (D.n + i) - R.y‖)
  have r1 : (D.A i : ℝ) * D.X = D.q i / D.a (D.n + i) - D.q i := by
    simp only [Data.A]; push_cast; field_simp
  have r2 : (D.B i : ℝ) = D.q i / D.a (D.n + i) ^ 2 - D.q i - D.A i := by
    simp only [Data.B]; push_cast; ring
  have r3 : (D.q i / D.a (D.n + i) ^ 2 : ℝ) * D.a (D.n + i) = D.q i / D.a (D.n + i) := by
    field_simp
  have r4 : (D.q i / D.a (D.n + i) ^ 2 : ℝ) * D.a (D.n + i) ^ 2 = D.q i := by field_simp
  have e : (D.q i / D.a (D.n + i) ^ 2 : ℝ) * R.node (D.n + i)
      = D.q i / D.a (D.n + i) ^ 2 * R.e (D.n + i)
        - 2 * (D.q i / D.a (D.n + i)) * R.F (R.z (D.n + i))
        - D.q i * ‖R.G (R.z (D.n + i))‖ ^ 2 := by
    rw [node]; linear_combination (-2 * R.F (R.z (D.n + i))) * r3
      - ‖R.G (R.z (D.n + i))‖ ^ 2 * r4
  have e1 : 2 * (D.A i : ℝ) * D.X * R.F (R.z (D.n + i))
      = 2 * (D.q i / D.a (D.n + i) - D.q i) * R.F (R.z (D.n + i)) := by rw [← r1]; ring
  have e2 : (D.B i : ℝ) * R.e (D.n + i)
      = (D.q i / D.a (D.n + i) ^ 2 - D.q i - D.A i) * R.e (D.n + i) := by rw [← r2]
  rw [e, e1]
  nlinarith

theorem mean_ineq (hs : 0 < ∑ i ∈ range D.n, (D.A i : ℝ))
    (hA : ∀ i ∈ range D.n, (0 : ℝ) ≤ D.A i) (p : V) :
    (∑ i ∈ range D.n, (D.A i : ℝ)) * R.F R.y ≤ ∑ i ∈ range D.n, D.A i * R.F (R.z (D.n + i)) ∧
    (∑ i ∈ range D.n, (D.A i : ℝ)) * ‖R.y - p‖ ^ 2
      ≤ ∑ i ∈ range D.n, D.A i * ‖R.z (D.n + i) - p‖ ^ 2 := by
  have h0 : ∑ i ∈ range D.n, (D.A i : ℝ) • (R.z (D.n + i) - R.y) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    conv_lhs => rhs; rw [y]
    rw [smul_smul, mul_one_div_cancel hs.ne', one_smul, sub_self]
  have hin : ∀ g : V, ∑ i ∈ range D.n, (D.A i : ℝ) * ⟪g, R.z (D.n + i) - R.y⟫ = 0 := by
    intro g
    have := congrArg (fun v => ⟪g, v⟫) h0
    simpa [inner_sum, inner_smul_right] using this
  constructor
  · have h1 := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (R.support R.y (R.z (D.n + i))) (hA i hi)
    simp only [mul_add, sum_add_distrib, hin, add_zero, ← sum_mul] at h1
    exact h1
  · have h1 : ∀ i ∈ range D.n, (D.A i : ℝ) * ‖R.y - p‖ ^ 2
        + 2 * (D.A i * ⟪R.y - p, R.z (D.n + i) - R.y⟫) ≤ D.A i * ‖R.z (D.n + i) - p‖ ^ 2 := by
      intro i hi
      have e : R.z (D.n + i) - p = (R.y - p) + (R.z (D.n + i) - R.y) := by abel
      rw [e, norm_add_sq_real]
      nlinarith [mul_nonneg (hA i hi) (sq_nonneg ‖R.z (D.n + i) - R.y‖)]
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, ← mul_sum, hin, mul_zero, add_zero, ← sum_mul] at h2
    exact h2

theorem list_sum_range (n : ℕ) (φ : ℕ → ℝ) : ((List.range n).map φ).sum = ∑ i ∈ range n, φ i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem chain_mem (c : ℕ) (l : List ℕ) (h : D.chain c l = true) :
    ∀ d ∈ l, c < d ∧ D.par d < d ∧ d < 2 * D.n := by
  induction l generalizing c with
  | nil => simp
  | cons d l ih =>
    simp only [Data.chain, Bool.and_eq_true, decide_eq_true_eq] at h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · omega
    · have := ih d h.2 e he; omega

/-- On a path that ends at `n+i`, all parents are internal. -/
theorem chain_internal (c i : ℕ) (l : List ℕ) (hi : i < D.n) (h : D.chain c (l ++ [D.n + i]) = true)
    (hp : D.par (D.n + i) = i) (hpar : ∀ k, k < D.n → D.par k ≤ k) :
    ∀ d ∈ l, D.par d < D.n := by
  have key : ∀ (l : List ℕ) (c : ℕ), D.chain c (l ++ [D.n + i]) = true → ∀ d ∈ l, d < D.n := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro c h e he
      simp only [List.cons_append, Data.chain, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih' := ih d h.2
      rcases List.mem_cons.1 he with rfl | he
      · cases l with
        | nil =>
          simp only [List.nil_append, Data.chain, Bool.and_eq_true, decide_eq_true_eq] at h
          have := h.2.1.1; omega
        | cons d' l =>
          have h1 := ih' d' (by simp)
          have h2 := (chain_mem e _ h.2 d' (by simp)).1
          omega
      · exact ih' e he
  intro d hd
  have := key l c h d hd
  have := hpar d this
  omega

/-- **The pointwise certificate.** -/
theorem pointwise {m : ℕ} {D : Data} (R : Real D (EuclideanSpace ℝ (Fin m)))
    (h : D.ok = true) :
    ∑ k ∈ range D.n, (D.pi k : ℝ) * R.node k
      + ∑ i ∈ range D.n, (D.q i / D.a (D.n + i) ^ 2 : ℝ) * R.node (D.n + i)
    ≤ ∑ i ∈ range D.n, (D.q i : ℝ) * R.word i := by
  simp only [Data.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hX⟩, hch⟩, hpt⟩, hpi⟩, hsg⟩, hU⟩, hC⟩, he⟩, hl⟩, htri⟩, hz⟩ := h
  have hpar : ∀ k, k < D.n → D.par k ≤ k ∨ k = 0 := fun k hk => by
    rcases hpi k hk with h | h
    · exact Or.inr h
    · exact Or.inl h.1.le
  have hU0 : ∀ k, 0 < k → k < D.n → D.par k < D.n := fun k h0 hk => by
    rcases hpi k hk with h | h <;> omega
  -- the right side is a sum of valid inequalities
  have hr : 0 ≤ R.val.poly D.rhs := by
    simp only [Data.rhs, poly_append, poly_flatMap]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (formPoly_nonneg _ _ _ _ hl htri)
    · refine List.sum_nonneg fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h0, h1, h2, h3⟩ := hU t ht
      exact R.uPoly_nonneg t h0 h1 h2 (hU0 _ h0 h1) h3
    · refine List.sum_nonneg fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2, h3⟩ := hC t ht
      exact R.cPoly_nonneg t h1 h2 h3
    · refine List.sum_nonneg fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      simp only [Data.epsPoly, poly_smul, poly_dot]
      exact mul_nonneg (by exact_mod_cast he t ht) real_inner_self_nonneg
  have hid := isZero_sound R.val _ hz
  rw [poly_append, poly_smul] at hid
  push_cast at hid
  -- the left side bounds the difference from below
  have hN : D.n - 1 < D.n := by omega
  have hstop : ∀ i ∈ range D.n, R.val.poly (D.stopPoly i)
      = D.q i * (R.word i - R.e (D.n + i) + 2 * R.F (R.z (D.n + i))
          + ‖R.G (R.z (D.n + i))‖ ^ 2)
        + (2 * D.A i * D.X * R.F R.y - 2 * D.a (D.n + i) * D.A i * R.F (R.z (D.n - 1))
          - 2 * D.a (D.n + i) * D.B i * R.F R.y + D.A i * ‖R.y - R.z (D.n - 1)‖ ^ 2
          - D.A i * ‖R.z i - (D.h (D.n + i) : ℝ) • R.G (R.z i) - R.z (D.n - 1)‖ ^ 2
          - D.B i * ‖R.z i - (D.h (D.n + i) : ℝ) • R.G (R.z i) - R.y‖ ^ 2) := by
    intro i hi
    have hi' := mem_range.1 hi
    have hp := hpt i hi'
    have hint : ∀ d ∈ D.tails i, D.par d < D.n := by
      have hc := hch i hi'
      intro d hd
      have h1 := chain_mem 0 _ hc d (List.mem_append_left _ hd)
      by_contra hcon
      push Not at hcon
      -- a terminal parent is impossible because the next node on the path would exceed it
      have key : ∀ (l : List ℕ) (c : ℕ), D.chain c (l ++ [D.n + i]) = true →
          ∀ d ∈ l, d < D.n := by
        intro l
        induction l with
        | nil => simp
        | cons d l ih =>
          intro c h e he
          simp only [List.cons_append, Data.chain, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases List.mem_cons.1 he with rfl | he
          · cases l with
            | nil =>
              simp only [List.nil_append, Data.chain, Bool.and_eq_true, decide_eq_true_eq] at h
              have := h.2.1.1; omega
            | cons d' l =>
              have h1 := ih e h.2 d' (by simp)
              have h2 := (chain_mem e _ h.2 d' (by simp)).1
              omega
          · exact ih d h.2 e he
      have := key _ 0 hc d hd
      omega
    have e1 : R.val.poly ((D.tails i).flatMap fun c => (1, Key.E c) :: D.stepPoly c)
        = ((D.tails i).map fun c => R.e c + R.step c).sum := by
      rw [poly_flatMap]
      refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
      rw [poly_cons, R.poly_step c (hint c hc)]
      simp [Val.key, val]
    have e2 : R.val.f D.n = R.F R.y := by simp [val]
    have e3 : R.val.f (D.n - 1) = R.F (R.z (D.n - 1)) := by simp [val, hN]
    have e4 : R.val.e 0 = R.e 0 := rfl
    have e5 := R.lin_start (D.n + i) (by omega)
    rw [hp] at e5
    simp only [Data.stopPoly, poly_append, poly_smul, poly_cons, poly_nil, poly_dot,
      lin_append, lin_neg, lin_pos, hN, ite_true, e5, e1, Val.key, e2, e3, e4,
      R.poly_step (D.n + i) (by omega), real_inner_self_eq_norm_sq]
    have e6 : R.z i - (D.h (D.n + i) : ℝ) • R.G (R.z i) - R.y + -(R.z (D.n - 1) - R.y)
        = R.z i - (D.h (D.n + i) : ℝ) • R.G (R.z i) - R.z (D.n - 1) := by abel
    rw [e6, norm_sub_rev R.y, word]
    push_cast; ring
  have hsum := sum_le_sum fun i hi => R.stop_ineq i (mem_range.1 hi) hX
    (hsg i (mem_range.1 hi)).2.1 (hsg i (mem_range.1 hi)).2.2.1.le
    (hsg i (mem_range.1 hi)).2.2.2.1 (hpt i (mem_range.1 hi))
  have hA : ∀ i ∈ range D.n, (0 : ℝ) < D.A i := fun i hi => by
    exact_mod_cast (hsg i (mem_range.1 hi)).2.2.1
  obtain ⟨hm1, hm2⟩ := R.mean_ineq (sum_pos hA ⟨0, mem_range.2 hn⟩)
    (fun i hi => (hA i hi).le) (R.z (D.n - 1))
  have hlhs : R.val.poly D.lhs = ∑ i ∈ range D.n, R.val.poly (D.stopPoly i)
      - ∑ k ∈ range D.n, (D.pi k : ℝ) * R.node k := by
    simp only [Data.lhs, poly_append, poly_flatMap, list_sum_range]
    rw [sum_congr rfl fun k hk => R.poly_node k (mem_range.1 hk), sum_neg_distrib]
    ring
  rw [sum_congr rfl hstop] at hlhs
  have hX' : (0 : ℝ) < D.X := by exact_mod_cast hX
  have hm1' := mul_le_mul_of_nonneg_left hm1 (by linarith : (0 : ℝ) ≤ 2 * D.X)
  simp only [sum_mul, mul_sum] at hm1' hm2
  have goal : 0 ≤ ∑ i ∈ range D.n, ((D.q i : ℝ) * R.word i
      - (D.q i / D.a (D.n + i) ^ 2 : ℝ) * R.node (D.n + i))
      - ∑ k ∈ range D.n, (D.pi k : ℝ) * R.node k := by
    have h1 : 0 ≤ R.val.poly D.lhs := by linarith
    rw [hlhs] at h1
    refine h1.trans (sub_le_sub_right ?_ _)
    have h2 := add_le_add (add_le_add hsum hm1') hm2
    simp only [← sum_add_distrib] at h2 ⊢
    have h3 : ∀ a b c : ℝ, a ≤ b → c - b = 0 → a ≤ c := fun a b c h1 h2 => by linarith
    rw [← sub_nonneg] at h2 ⊢
    rw [← sum_sub_distrib] at h2 ⊢
    refine h2.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    ring
  rw [sum_sub_distrib] at goal
  linarith

end Real

end Cert
