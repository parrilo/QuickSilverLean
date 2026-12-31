import LeanCertificates.Lower.Levels
import LeanCertificates.Lower.TableData

/-! # The checker for the seven-bit table

The interval `[1, 1.7)` is cut into 1024 equal bins, `x = 1.7^i y`. In each bin, rows `-9 ≤ i ≤ 3`
are checked cell by cell and combined by dynamic programming over six-bit states. -/

namespace Lower.Fix

/-- Data of the check: table entries (units `2^-16`) and fresh fraction (thousandths). -/
structure Dat where
  c : Array ℤ
  f : Array ℤ
  fr : ℕ

def dat : Dat := ⟨cT, fT, 877⟩

/-- `y s^i` with `y = (10240 + 7 e)/10240`. -/
def kn (e : ℕ) (i : ℤ) : ℕ × ℕ :=
  ((10240 + 7 * e) * 17 ^ i.toNat * 10 ^ (-i).toNat, 10240 * 10 ^ i.toNat * 17 ^ (-i).toNat)

/-- Thresholds, out of 1024, for the new bit when the old bit is `b`. Any function would do. -/
def pol (e : ℕ) (i : ℤ) (b : Bool) : ℕ :=
  if i < -3 then (if b then 1024 else 0)
  else if 3 < i then 0
  else
    let (n, m) := kn e i
    let x : ℤ := 1000000 * (2 * n + 7 * 17 ^ i.toNat * 10 ^ (-i).toNat)
    let d : ℤ := 2 * m
    if 5759489 * d ≤ x then 0
    else if 5058918 * d ≤ x then
      (if b then (1024 * 165855 * (5759489 * d - x) / (1000000 * 700571 * d)).toNat else 0)
    else if b then 1024
    else if 2167729 * d ≤ x then 1024
    else if x ≤ 1265046 * d then
      (1024 * 15119 * (290000 * d - |x - 550000 * d|) / (1000000 * 290000 * d)).toNat
    else min 1024 (Nat.sqrt (1024 ^ 2 * (x - 1265046 * d) ^ 3 / (902683 * d) ^ 3).toNat)

/-- The word with bits `z < t` for the seven thresholds `t`. -/
def wdOf (us : List ℕ) (z : ℕ) : ℕ := us.foldr (fun t w => 2 * w + (if z < t then 1 else 0)) 0

/-- The next breakpoint after `z`. -/
def nxt (us : List ℕ) (z : ℕ) : ℕ := us.foldr (fun t h => if z < t then min t h else h) 1024

/-- Constant pieces of `z ↦ wdOf us z` on `[z, 1024)`, with their lengths. -/
def segs (us : List ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, z => (List.range (1024 - z)).map fun k => (wdOf us (z + k), 1)
  | n + 1, z => if z < 1024 then (wdOf us z, nxt us z - z) :: segs us n (nxt us z) else []

def thr (pl : Array ℕ) (r j : ℕ) : List ℕ :=
  (List.range 7).map fun t => pl.getD (2 * (r + t) + (if j.testBit t then 1 else 0)) 0

/-- Upper bound for `2^40 per(y, t)`, `t ∈ [tl, th] / 2^40`. -/
def perU (A : Array ℤ) (y tl th : ℤ) : ℤ :=
  let L := logU A (y + th).toNat y.toNat
  cd ((y + (if 0 ≤ L then th else tl)) * L) S - tl

/-- Lower bound for `2^40 per(1, b)`, `b ∈ [l, h] / 2^40`. -/
def phL (A : Array ℤ) (l h : ℤ) : ℤ :=
  let L := logL A (S + l).toNat (2 ^ 40)
  ((S + (if 0 ≤ L then l else h)) * L) / S - h

/-- Unverified guess for the change of the stay mass. -/
def wit (Q u V a b : ℤ) : ℤ :=
  let hi := min (u + a) (V + b)
  let clip (e : ℤ) := max (min e (hi - u / 50 - 1)) (-Q + Q / 50 + 1)
  let step (e : ℤ) := e - ((Q + e) * u * V - Q * (u + a - e) * (V + b - e)) / (u * V + Q * (u + a - e + V + b - e))
  let e := clip (Q * (a * V + b * u) / (u * V + Q * (u + V)))
  clip (step (clip (step (clip (step e)))))

/-- Per-word constants: enclosure of `b`, lower bound for `per(1, b)`. -/
structure WC where
  bl : Array ℤ
  bh : Array ℤ
  ph : Array ℤ

/-- Enclosure of `s^(-p)`, `s = 17/10`. -/
def kR : Knot := Knot.make 17 10

def mkB (D : Dat) (j : ℕ) : ℤ × ℤ :=
  let x := D.c.getD (j % 32) 0 * 2 ^ 24; let y := D.c.getD (j / 2 % 32) 0 * 2 ^ 24
  let z := D.c.getD (j / 4 % 32) 0 * 2 ^ 24
  (x - cd (27 * kR.wh * y) (10 * S) + 17 * kR.wl * kR.wl * z / (10 * S * S),
   x - 27 * kR.wl * y / (10 * S) + cd (17 * kR.wh * kR.wh * z) (10 * S * S))

def mkWC (A : Array ℤ) (D : Dat) : WC :=
  let b := (Array.range 128).map (mkB D)
  ⟨b.map (·.1), b.map (·.2), b.map fun x => phL A x.1 x.2⟩

/-- Lower bound for `2^40 log H(n/m)`, and upper bound. -/
def lhL (A : Array ℤ) (e : ℕ) (i : ℤ) : ℤ :=
  let k := kn e i; logL A (k.2 ^ 2 + ((k.2 : ℤ) - k.1).natAbs ^ 2) (2 * k.2 ^ 2)
def lhU (A : Array ℤ) (e : ℕ) (i : ℤ) : ℤ :=
  let k := kn e i; logU A (k.2 ^ 2 + ((k.2 : ℤ) - k.1).natAbs ^ 2) (2 * k.2 ^ 2)

/-- Lower bound for `2^40 D(x)`, `D(x) = ℓ(x) - 2.7 ℓ(x/1.7) + 1.7 ℓ(x/1.7²)`, at a bin end. -/
def dL (A : Array ℤ) (e : ℕ) (i : ℤ) : ℤ :=
  (10 * lhL A e i - 27 * lhU A e (i - 1) + 17 * lhL A e (i - 2)) / 10

def nlev : List (ℤ × ℕ) := lev.map fun v => (7208 - (v : ℤ), 8192)

/-- Data common to the 128 cells of one row. -/
structure Row where
  D : ℤ
  Q : ℤ
  u : ℤ
  V : ℤ
  w0 : ℤ
  w1 : ℤ
  good : Bool

def mkRow (A : Array ℤ) (dt : Dat) (e : ℕ) (i : ℤ) : Row :=
  let p0 := kn e i; let p1 := kn (e + 1) i
  let k0 := Knot.make p0.1 p0.2; let k1 := Knot.make p1.1 p1.2
  let dx := cd (S * (p1.1 * p0.2 - p0.1 * p1.2)) (p0.2 * p1.2)
  { D := min (dL A e i) (dL A (e + 1) i) - cd (3 * dx * dx) (8 * S)
    Q := k1.QL
    u := -ufU k0 k1 (-7208, 8192) nlev
    V := dt.fr * (S - k0.QH) / 1000
    w0 := k0.wh, w1 := k1.wl
    good := k0.ok A && k1.ok A && 0 < k1.QL && 0 < -ufU k0 k1 (-7208, 8192) nlev
      && 0 < (dt.fr : ℤ) * (S - k0.QH) / 1000 }

/-- One cell: success flag and lower bound for `2^40 G`. -/
def cell (A : Array ℤ) (dt : Dat) (W : WC) (R : Row) (sg : List (ℕ × ℕ)) (j : ℕ) : Bool × ℤ :=
  let al := (sg.map fun s => (s.2 : ℤ) * W.bl.getD s.1 0).sum / 1024
  let ah := cd (sg.map fun s => (s.2 : ℤ) * W.bh.getD s.1 0).sum 1024
  let pr := (sg.map fun s => (s.2 : ℤ) * dt.c.getD (s.1 % 32) 0).sum
  let bo := (sg.map fun s => (s.2 : ℤ) * dt.f.getD s.1 0).sum
  let bl := W.bl.getD j 0; let bh := W.bh.getD j 0
  let E := wit R.Q R.u R.V ah bh
  let g := R.D * pr / 2 ^ 26 + bo * 2 ^ 14 - dt.f.getD j 0 * 2 ^ 24
    - (perU A R.Q E E + perU A R.u (al - E) (ah - E) + perU A R.V (bl - E) (bh - E) - W.ph.getD j 0)
  (0 < R.Q + E && 0 < R.u + (al - E) && 0 < R.V + (bl - E), if 0 ≤ g then g * R.w1 / S else g * R.w0 / S)

/-- One step of the dynamic program: `none` if some cell fails. -/
def dpStep (A : Array ℤ) (dt : Dat) (W : WC) (pl : Array ℕ) (R : Row) (r : ℕ) (M : Array ℤ) : Option (Array ℤ) :=
  let vs := (Array.range 128).map fun j => cell A dt W R (segs (thr pl r j) 8 0) j
  if R.good && vs.all (·.1) then
    some ((Array.range 64).map fun t =>
      min (M.getD (2 * t % 64) 0 + (vs.getD (2 * t) (false, 0)).2)
        (M.getD ((2 * t + 1) % 64) 0 + (vs.getD (2 * t + 1) (false, 0)).2))
  else none

def dpRun (A : Array ℤ) (dt : Dat) (W : WC) (pl : Array ℕ) (e : ℕ) : ℕ → Option (Array ℤ)
  | 0 => some (Array.replicate 64 0)
  | r + 1 => (dpRun A dt W pl e r).bind fun M => dpStep A dt W pl (mkRow A dt e ((r : ℤ) - 9)) r M

/-- Thresholds of the rows `-9, …, 9`, as an array. -/
def plOf (e : ℕ) : Array ℕ := (Array.range 38).map fun a => pol e ((a / 2 : ℕ) - 9) (a % 2 == 1)

/-- The rows above 3: a potential on six-bit states. -/
def tailG (A : Array ℤ) (dt : Dat) (W : WC) (j : ℕ) : ℤ :=
  let k := Knot.make (17 ^ 4) (10 ^ 4)
  0 - dt.f.getD j 0 * 2 ^ 24 - (perU A (dt.fr * (S - k.QH) / 1000) (W.bl.getD j 0) (W.bh.getD j 0) - W.ph.getD j 0)

def rmul (v : ℤ) : ℤ := if 0 ≤ v then v * kR.wl / S else v * kR.wh / S

def tailV (g : Array ℤ) : ℕ → Array ℤ
  | 0 => Array.replicate 64 0
  | n + 1 => let v := tailV g n
    (Array.range 64).map fun t =>
      min (if t = 0 then 0 else 2 ^ 60) (min (g.getD t 0 + rmul (v.getD (t / 2) 0))
        (g.getD (t + 64) 0 + rmul (v.getD ((t + 64) / 2) 0))) - 1

/-- Lower bound for `2^40` times the sum over the rows from `-9` on, for `y` in bin `e`. -/
def binM (A : Array ℤ) (dt : Dat) (W : WC) (v : Array ℤ) (e : ℕ) : Option ℤ :=
  (dpRun A dt W (plOf e) e 13).bind fun M =>
    let k0 := Knot.make (kn e 4).1 (kn e 4).2; let k1 := Knot.make (kn (e + 1) 4).1 (kn (e + 1) 4).2
    if k0.ok A && k1.ok A then
      some ((List.range 64).foldr (fun t a =>
        min a (M.getD t 0 + (if 0 ≤ v.getD t 0 then v.getD t 0 * k1.wl / S else v.getD t 0 * k0.wh / S))) (2 ^ 60))
    else none

/-- Contribution of bin `e`: the previous bound times the length of the bin in `log y`. -/
def binE (A : Array ℤ) (dt : Dat) (W : WC) (v : Array ℤ) (e : ℕ) : Option ℤ :=
  (binM A dt W v e).map fun m =>
    if 0 ≤ m then m * logL A (10240 + 7 * (e + 1)) (10240 + 7 * e) / S
      else m * logU A (10240 + 7 * (e + 1)) (10240 + 7 * e) / S

def tailVec (A : Array ℤ) (dt : Dat) (W : WC) : Array ℤ := tailV ((Array.range 128).map (tailG A dt W)) 120

/-- Sum over the bins `a, …, a + n - 1`. -/
def totE (A : Array ℤ) (dt : Dat) (W : WC) (v : Array ℤ) (a : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | n + 1 => (totE A dt W v a n).bind fun s => (binE A dt W v (a + n)).map (s + ·)

end Lower.Fix
