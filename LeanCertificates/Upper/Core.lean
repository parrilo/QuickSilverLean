import LeanCertificates.Upper.Terminal

/-!
# The join theorem

A rule is a finite tree with calls `0, …, n-1`. Stop `i` has probability `q i` and ends with a
step `H i` and a last call; with probability `r i` the walk takes a step `L i` instead and the
whole rule starts again. A certificate is a set of multipliers for which the parent inequality
minus all paid terms dominates a quadratic form `Q`. The certificate inequality is linear in the
multipliers.
-/

open scoped RealInnerProductSpace
open Finset

namespace Rec

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Positions on the tree -/

section Tree
variable (par : ℕ → ℕ) (h : ℕ → ℝ) (G : V → V) (out : V → Draw → V)

/-- Start of the block at node `k`. -/
noncomputable def st (x : V) (ω : Draws) (k : ℕ) : V :=
  if _h : par k < k then
    let z := out (st x ω (par k)) (ω (par k))
    z - h k • G z
  else x
termination_by k

/-- Output of the block at node `k`. -/
noncomputable def nd (x : V) (ω : Draws) (k : ℕ) : V := out (st par h G out x ω k) (ω k)

theorem st_eq (x : V) (ω : Draws) {k : ℕ} (hk : par k < k) : st par h G out x ω k
    = nd par h G out x ω (par k) - h k • G (nd par h G out x ω (par k)) := by
  rw [st, dite_eq_left hk]; rfl

/-- `j` lies in the subtree of `k`. -/
inductive Desc (k : ℕ) : ℕ → Prop
  | refl : Desc k k
  | step {j : ℕ} : par j < j → Desc k (par j) → Desc k j

variable {par}

theorem Desc.le {k j : ℕ} (hd : Desc par k j) : k ≤ j := by
  induction hd with
  | refl => exact le_rfl
  | step h1 _ ih => omega

theorem nd_indep (x : V) (ω : Draws) (k : ℕ) (d : Draw) (j : ℕ) (hj : ¬ Desc par k j) :
    st par h G out x (Function.update ω k d) j = st par h G out x ω j ∧
    nd par h G out x (Function.update ω k d) j = nd par h G out x ω j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hne : j ≠ k := by rintro rfl; exact hj .refl
    have hs : st par h G out x (Function.update ω k d) j = st par h G out x ω j := by
      by_cases hp : par j < j
      · rw [st_eq _ _ _ _ _ _ hp, st_eq _ _ _ _ _ _ hp,
          (ih _ hp fun h => hj (.step hp h)).2]
      · rw [st, dite_eq_right hp, st, dite_eq_right hp]
    exact ⟨hs, by rw [nd, nd, hs, Function.update_of_ne hne]⟩

theorem st_self (x : V) (ω : Draws) (k : ℕ) (d : Draw) :
    st par h G out x (Function.update ω k d) k = st par h G out x ω k := by
  by_cases hp : par k < k
  · rw [st_eq _ _ _ _ _ _ hp, st_eq _ _ _ _ _ _ hp, (nd_indep h G out x ω k d (par k)
      fun hd => by have := hd.le; omega).2]
  · rw [st, dite_eq_right hp, st, dite_eq_right hp]

end Tree

/-! ### Certificates -/

/-- Geometry and sampling law of a rule. `y`, `l` are the size and squared-gradient coefficient
requested at each stop. -/
structure Geo where
  n : ℕ
  par : ℕ → ℕ
  h : ℕ → ℝ
  a : ℕ → ℝ
  w : ℕ → ℝ
  q : ℕ → ℝ
  H : ℕ → ℝ
  b : ℕ → ℝ
  r : ℕ → ℝ
  L : ℕ → ℝ
  y : ℕ → ℝ
  l : ℕ → ℝ

/-- Multipliers. `pi, γ, u` weight the primitive, the squared gradient and the self comparison of
an earlier call, `U` its comparisons with other calls, `ν` with the external point; `C, Cm, η`
weight supporting-plane gaps; `M, A₀, A, B, ρ` belong to the last calls. -/
structure Mult where
  pi : ℕ → ℝ
  γ : ℕ → ℝ
  u : ℕ → ℝ
  U : List (ℕ × ℕ × ℝ)
  ν : ℕ → ℝ
  C : List (ℕ × ℕ × ℝ)
  Cm : ℕ → ℝ
  η : ℕ → ℝ
  M : ℕ → ℝ
  A₀ : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  ρ : ℕ → ℝ
  diag : ℝ
  t₀ : ℝ

/-- Coordinates of the leftover form: positions, gradients and the external point. -/
inductive Atom
  | z (k : ℕ)
  | g (k : ℕ)
  | y
  deriving DecidableEq

section Main
variable (D : Geo) (m : Mult)

/-- Start of call `k` in terms of the outputs. -/
def sv (v : Atom → V) (k : ℕ) : V := v (.z (D.par k)) - D.h k • v (.g (D.par k))

/-- `U_k(p)` with function value `fp` at `p`. -/
def cv (e : ℕ → ℝ) (v : Atom → V) (k : ℕ) (fp : ℝ) (p : V) : ℝ :=
  2 * D.a k * fp + ‖sv D v k - p‖ ^ 2 - ‖v (.z k) - p‖ ^ 2 - e k

/-- Supporting-plane gap at `p` of the plane at `z_i`. -/
def gap (f : ℕ → ℝ) (v : Atom → V) (i : ℕ) (fp : ℝ) (p : V) : ℝ :=
  fp - f i - ⟪v (.g i), p - v (.z i)⟫

/-- Energy of the bridge of length `x` after call `i`. -/
def br (f : ℕ → ℝ) (v : Atom → V) (x : ℝ) (i : ℕ) : ℝ :=
  2 * x * f i - x ^ 2 * ‖v (.g i)‖ ^ 2

/-- The parent side, after the last calls have been averaged. The center is the origin. -/
def lhs (e f : ℕ → ℝ) (fy fm : ℝ) (v : Atom → V) : ℝ :=
  (∑ k ∈ Ico 1 D.n, D.w k * (e k + br f v (D.h k) (D.par k)))
  + (∑ i ∈ range D.n, (D.q i * br f v (D.H i) i + D.r i * br f v (D.L i) i))
  + (∑ i ∈ range D.n, D.q i * (2 * (m.M i * D.b i - D.y i) * fm
      - m.A i * (2 * D.b i * f (D.n - 1) + ‖v (.z i) - D.H i • v (.g i) - v (.z (D.n - 1))‖ ^ 2)
      - m.B i * (2 * D.b i * fm + ‖v (.z i) - D.H i • v (.g i)‖ ^ 2)
      + (m.A i - m.ρ i) * ‖v (.z (D.n - 1))‖ ^ 2))
  + m.diag * ‖v .y‖ ^ 2
  + m.t₀ * ((∑ k ∈ Ico 1 D.n, D.w k * (cv D e v k fy (v .y)
        + 2 * D.h k * gap f v (D.par k) fy (v .y)))
      + ∑ i ∈ range D.n, 2 * (D.q i * D.H i + D.r i * D.L i) * gap f v i fy (v .y))

/-- The paid terms. -/
def rhs (e f : ℕ → ℝ) (fy fm : ℝ) (v : Atom → V) : ℝ :=
  (- 2 * D.a 0 * f 0 - m.γ 0 * ‖v (.g 0)‖ ^ 2)
  + (∑ k ∈ Ico 1 D.n, (m.pi k * (e k - 2 * D.a k * f k) - m.γ k * ‖v (.g k)‖ ^ 2
      + m.u k * (2 * D.a k * f k + ‖sv D v k - v (.z k)‖ ^ 2 - e k)))
  + (m.U.map fun c => c.2.2 * cv D e v c.1 (f c.2.1) (v (.z c.2.1))).sum
  + (∑ k ∈ Ico 1 D.n, m.ν k * cv D e v k fy (v .y))
  + (m.C.map fun c => c.2.2 * gap f v c.2.1 (f c.1) (v (.z c.1))).sum
  + (∑ i ∈ range D.n, m.Cm i * gap f v i fm 0)
  + (∑ i ∈ range D.n, m.η i * gap f v i fy (v .y))

end Main

/-- A valid certificate with leftover form `Q` and variance payments `κ`. -/
structure Cert (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Geo) (m : Mult) (Q : (Atom → V) → ℝ) (κ : ℕ → ℝ) : Prop where
  main : ∀ (e f : ℕ → ℝ) (fy fm : ℝ) (v : Atom → V),
    Q v ≤ lhs D m e f fy fm v - rhs D m e f fy fm v
  quad : IsQuad Q
  psd : ∀ v, 0 ≤ Q v
  sub : ∀ k, 1 ≤ k → k < D.n → ∀ v : Atom → V,
    (∀ j < D.n, ¬ Desc D.par k j → v (.z j) = v .y ∧ v (.g j) = 0) →
    κ k * ‖v (.z k) - v .y‖ ^ 2 ≤ Q v
  Upos : ∀ c ∈ m.U, 0 ≤ c.2.2 ∧ 1 ≤ c.1 ∧ c.1 < D.n ∧ c.2.1 < D.n ∧ ¬ Desc D.par c.1 c.2.1
  νpos : ∀ k, 1 ≤ k → k < D.n → 0 ≤ m.ν k
  Cpos : ∀ c ∈ m.C, 0 ≤ c.2.2
  Cmpos : ∀ i < D.n, 0 ≤ m.Cm i
  ηpos : ∀ i < D.n, 0 ≤ m.η i
  upos : ∀ k, 1 ≤ k → k < D.n → 0 ≤ m.u k
  pipos : ∀ k, 1 ≤ k → k < D.n → 0 ≤ m.pi k

/-- Signs and normalization of a rule. -/
structure Geo.Ok (D : Geo) : Prop where
  n0 : 0 < D.n
  par_lt : ∀ k, 1 ≤ k → k < D.n → D.par k < k
  a0 : ∀ k < D.n, 0 ≤ D.a k
  b0 : ∀ i < D.n, 0 ≤ D.b i
  h0 : ∀ k < D.n, 0 ≤ D.h k
  w0 : ∀ k < D.n, 0 ≤ D.w k
  q0 : ∀ i < D.n, 0 ≤ D.q i
  r0 : ∀ i < D.n, 0 ≤ D.r i
  H0 : ∀ i < D.n, 0 ≤ D.H i
  L0 : ∀ i < D.n, 0 ≤ D.L i
  w_root : D.w 0 = 1

/-- What the parent label `(t, c)` and the child labels have to satisfy. -/
structure Transfer (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Geo) (m : Mult) (κ : ℕ → ℝ) (t c : ℝ) (d t' c' : ℕ → ℝ) (db tb cb : ℕ → ℝ) : Prop where
  t₀0 : m.t₀ ≤ t
  grad : ∀ k, 1 ≤ k → k < D.n → m.γ k ≤ m.pi k * ((1 - d k) * D.a k ^ 2)
  early_t : ∀ k, 1 ≤ k → k < D.n → m.pi k * t' k ≤ m.u k
  early_c : ∀ k, 1 ≤ k → k < D.n → m.pi k * c' k ≤ 2 * m.u k + κ k
  last_grad : ∀ i < D.n, D.l i ≤ m.M i * ((1 - db i) * D.b i ^ 2)
  last_t : ∀ i < D.n, 0 ≤ tb i
  center : ∃ χ : ℝ, 0 < χ ∧ ∀ i < D.n, m.A₀ i = χ * (m.M i * D.b i - D.y i) ∧ 0 < m.A₀ i
  mass : 0 < ∑ i ∈ range D.n, D.q i
  stop : ∃ (lam : ℝ) (σ : ℕ → ℝ), m.diag ≤ (∑ i ∈ range D.n, D.q i * σ i) ∧ ∀ i < D.n,
    StopOK V t c lam (tb i) (cb i) (m.M i) (m.A₀ i) (m.A i) (m.B i) (σ i) (m.ρ i)

end Rec
