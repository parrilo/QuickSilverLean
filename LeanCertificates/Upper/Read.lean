import LeanCertificates.Upper.Check

/-!
# Reading the exported rules

Nothing in this file needs a proof. It parses numbers and computes geometry and multipliers;
every identity and inequality is verified afterwards by the checks.
-/

open Sparse

namespace Rec

abbrev Arr := Array ℚ

def Arr.at (A : Arr) (i : ℕ) : ℚ := A.getD i 0
def Arr.sum (A : Arr) : ℚ := A.foldl (· + ·) 0
def argmax (A : Arr) : ℕ :=
  (List.range A.size).foldl (fun b i => if A.at b < A.at i then i else b) 0
def tab (n : ℕ) (f : ℕ → ℚ) : Arr := (Array.range n).map f
def addAt (A : Arr) (i : ℕ) (x : ℚ) : Arr := A.modify i (· + x)

/-- One tree as exported. -/
structure Raw where
  n : ℕ
  par : Array ℕ
  s : Arr
  a : Arr
  q : Arr
  b : Arr
  e : Arr
  u : Arr
  v : Arr
  U : List (ℕ × ℕ × ℚ)
  C : List (ℕ × ℕ × ℚ)
  J : Arr
  fy : Arr
  r : Arr
  L : Arr
  delta : Arr
  shift : Arr
  room : Arr
  mix : Arr
  chi : ℚ
  d : ℚ
  t₀ : ℚ
  diag : ℚ
  ord : Array ℕ

instance : Inhabited Raw :=
  ⟨⟨0, #[], #[], #[], #[], #[], #[], #[], #[], [], [], #[], #[], #[], #[], #[], #[], #[], #[], 0, 0, 0,
    0, #[]⟩⟩

/-- Parse whitespace separated tokens. -/
def toks (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
def nats (s : String) : Array ℕ := ((toks s).map String.toNat!).toArray

/-- First token `k`, then integers to be divided by `10^k`. -/
def rats (s : String) : Arr :=
  match toks s with
  | [] => #[]
  | k :: l => let D := 10 ^ k.toNat!; (l.map fun t => mkRat t.toInt! D).toArray

def triples (ix : Array ℕ) (c : Arr) : List (ℕ × ℕ × ℚ) :=
  (List.range c.size).map fun k => (ix.getD (2 * k) 0, ix.getD (2 * k + 1) 0, c.at k)

/-- A tree occupies 21 lines. -/
def readRaw (l : List String) : Raw :=
  let A := l.toArray
  let g := fun i => A.getD i ""
  let par := nats (g 0)
  let k := rats (g 19)
  { n := par.size, par := par, s := rats (g 1), a := rats (g 2), q := rats (g 3), b := rats (g 4),
    e := rats (g 5), u := rats (g 6), v := rats (g 7), U := triples (nats (g 8)) (rats (g 9)),
    C := triples (nats (g 10)) (rats (g 11)), J := rats (g 12), fy := rats (g 13), r := rats (g 14),
    L := rats (g 15), delta := rats (g 16), shift := rats (g 17), room := rats (g 18),
    chi := k.at 0, d := k.at 1, t₀ := k.at 2, diag := k.at 3, mix := rats (g 20),
    ord := nats (g 21) }

/-- Which certificate to build. -/
inductive Mode
  /-- the endpoint of an interpolating rule at allowance zero -/
  | zero
  /-- a rule with fixed ratios -/
  | plain
  /-- the upper endpoint of an interpolating rule, with the `e` of the other endpoint -/
  | top (old : Arr)
  /-- a paired head with the requested sizes and gradient coefficients -/
  | head (y l : Arr)

/-- Round up to 40 digits. -/
def roundUp (x : ℚ) : ℚ := mkRat (-((-x * 10 ^ 40).floor)) (10 ^ 40)

structure End where
  G : GQ
  m : MQ
  x : Arr
  σ : ℚ
  ord : Array ℕ

/-- Coefficients of the linear part for the keys `n, …, 2 n - 1`. -/
def fCoef (G : GQ) (m : MQ) : Arr :=
  (norm (keys G m)).foldl (fun A p => if G.n ≤ p.1 ∧ p.1 < 2 * G.n then A.modify (p.1 - G.n) (· + p.2)
    else A) (tab G.n fun _ => 0)

def mkEnd (R : Raw) (mode : Mode) : End := Id.run do
  let n := R.n
  let N := n - 1
  let par := R.par
  let kids : Array (List ℕ) := (List.range' 1 (n - 1)).foldl
    (fun K i => K.modify (par.getD i 0) (i :: ·)) (Array.replicate n [])
  let q := addAt R.q (argmax R.q) (1 - R.q.sum - R.r.sum)
  let iq := argmax q
  let y : Arr := match mode with | .head y _ => y | _ => tab n fun _ => 1
  let x := tab n fun i => 1 - R.s.at i
  let z := if R.delta.isEmpty then tab n fun _ => 0 else
    let ex := (tab n fun i => R.r.at i * (R.s.at i + R.L.at i) + q.at i * (1 - y.at i)
      + q.at i * R.delta.at i).sum
    addAt R.delta iq (-ex / q.at iq)
  let h := tab n fun i => if i = 0 then 0 else R.s.at i - R.s.at (par.getD i 0) - R.a.at i
  let H := tab n fun i => 1 - R.s.at i - R.b.at i + z.at i
  let w := (List.range' 1 (n - 1)).foldr (fun i w => addAt w (par.getD i 0) (w.at i))
    (tab n fun i => q.at i + R.r.at i)
  let a := R.a
  let b := R.b
  let e : Arr := R.e.setIfInBounds 0 (a.at 0 ^ 2)
  let isZero : Bool := match mode with | .zero => true | _ => false
  let pi := tab n fun i => if isZero then e.at i / a.at i ^ 2 else roundUp (e.at i / a.at i ^ 2)
  let d := R.d
  let l : Arr := match mode with
    | .head _ l => l
    | .zero => tab n fun _ => 1
    | _ => tab n fun _ => 1 - d
  let M : Arr := match mode with
    | .zero => tab n fun i => 1 / b.at i ^ 2
    | .top _ => tab n fun i => roundUp ((1 - d + d * R.v.at i) / b.at i ^ 2)
    | _ => tab n fun i => roundUp (l.at i / ((1 - d * R.v.at i) * b.at i ^ 2))
  let γ : Arr := match mode with
    | .zero => e
    | .top old => tab n fun i => e.at i - d * R.u.at i * max (if i = 0 then a.at 0 ^ 2 else old.at i) (e.at i)
    | _ => tab n fun i => (1 - d * R.u.at i) * e.at i
  let ksum := fun (i : ℕ) (f : ℕ → ℚ) => ((kids.getD i []).map f).foldl (· + ·) 0
  let t₀ := R.t₀
  let zr := tab n fun i => ksum i (R.J.at ·) - R.J.at i
  let fy := if t₀ = 0 then tab n fun _ => 0 else
    addAt R.fy (argmax (tab n fun i => R.fy.at i + t₀ * H.at i * q.at i))
      (-(R.fy.sum + (tab n fun i => zr.at i * x.at i).sum))
  -- comparisons
  let mut rows : Array (List (ℕ × ℚ)) := R.U.foldr (fun c A => A.modify c.1 ((c.2.1, c.2.2) :: ·))
    (Array.replicate n [])
  for i in List.range' 1 (n - 1) do
    let row := rows.getD i []
    let k := (row.foldl (fun (b : ℕ × ℚ) p => if b.2 < p.2 then p else b) (0, -1)).1
    let mass := pi.at i - w.at i - R.J.at i - (row.map (·.2)).foldl (· + ·) 0
    if isZero then
      let j := (row.foldl (fun (b : ℕ × ℚ) p =>
        let t := p.2 * |R.s.at k - R.s.at p.1|
        if b.2 < t then (p.1, t) else b) (0, -1)).1
      let mom := pi.at i * a.at i - R.s.at i * w.at i + x.at i * R.J.at i
        - (row.map fun p => p.2 * (R.s.at i - R.s.at p.1)).foldl (· + ·) 0
      let dl := (mom - mass * (R.s.at i - R.s.at k)) / (R.s.at k - R.s.at j)
      rows := rows.setIfInBounds i (row.map fun p =>
        (p.1, p.2 + (if p.1 = j then dl else 0) + if p.1 = k then mass - dl else 0))
    else
      rows := rows.setIfInBounds i (row.map fun p => if p.1 = k then (k, p.2 + mass) else p)
  let U := (List.range n).flatMap fun i =>
    ((rows.getD i []).filter fun p => p.1 ≠ i).map fun p => (i, p.1, p.2)
  let u := tab n fun i => (((rows.getD i []).filter fun p => p.1 = i).map (·.2)).foldl (· + ·) 0
  -- last calls
  let chi := match mode with | .zero => 1 / x.at N | _ => if R.chi = 0 then 1 / x.at N else R.chi
  let A₀ := tab n fun i => chi * (M.at i * b.at i - y.at i)
  let A := tab n fun i => A₀.at i + (M.at i - 1) * R.shift.at i
  let B := tab n fun i => M.at i - 1 - A.at i
  let ρ := tab n fun i => if R.shift.at i = 0 then 0 else
    roundUp ((M.at i - 1) * R.shift.at i ^ 2 / R.room.at i)
  let ν := tab n fun i => if i = 0 then 0 else R.J.at i + t₀ * w.at i
  let η := tab n fun i => 2 * (fy.at i + ksum i (fun k => h.at k * (R.J.at k + t₀ * w.at k))
    + t₀ * (q.at i * H.at i + R.r.at i * R.L.at i))
  let C := R.C.map fun c => (c.1, c.2.1, 2 * c.2.2)
  let G : GQ := { n := n, par := fun i => par.getD i 0, h := h.at, a := a.at, w := w.at, q := q.at,
                  H := H.at, b := b.at, r := R.r.at, L := R.L.at, y := y.at, l := l.at }
  let m : MQ := { pi := pi.at, γ := γ.at, u := u.at, U := U, ν := ν.at, C := C, Cm := fun _ => 0,
                  η := η.at, M := M.at, A₀ := A₀.at, A := A.at, B := B.at, ρ := ρ.at,
                  diag := R.diag, t₀ := t₀ }
  let c := fCoef G m
  let Cm := tab n fun i => -c.at i
  let σ : ℚ := if isZero ∧ t₀ ≠ 0 then 1 else 0
  let m : MQ := { m with Cm := Cm.at }
  if isZero then
    -- the scaled form must have zero row sums
    let K := 2 * n + 1
    let g := (norm (diags K (norm (expand K (scaled n x.at σ) (terms G m))))).foldl
      (fun A p => A.modify p.1 (· + p.2)) (tab K fun _ => 0)
    let c := tab n fun i => if i = N then 0 else -2 * g.at (n + i) / x.at N
    let c := m.C.foldl (fun c p => if p.1 = N then addAt c p.2.1 p.2.2 else c) c
    let m : MQ := { m with C := m.C.filter (fun p => p.1 ≠ N) ++
                             (List.range N).map (fun i => (N, i, c.at i)),
                           Cm := fun _ => 0 }
    let c := fCoef G m
    let Cm := tab n fun i => -c.at i
    let m : MQ := { m with Cm := Cm.at }
    return ⟨G, m, x, σ, R.ord⟩
  return ⟨G, m, x, σ, R.ord⟩

def End.ok (E : End) (κ : ℕ → ℚ) : Bool := certOk E.G E.m E.x.at E.σ E.ord κ

end Rec
