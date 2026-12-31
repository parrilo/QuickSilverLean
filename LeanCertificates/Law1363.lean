import LeanCertificates.Join
import LeanCertificates.Data

/-!
# Jason Altschuler's 368-stop law and its finite checks

Source: `Jason/Dec13_StrongerUB_1.3667/details/law.json`, exported by `scripts/export_law.py`.
-/

namespace Law1363

def rat (s : String) : ℚ :=
  match s.splitOn "/" with
  | [p, q] => (p.toInt! : ℚ) / (q.toNat! : ℚ)
  | _ => 0

def triples : List String → List (ℕ × ℕ × ℚ)
  | a :: b :: c :: l => (a.toNat!, b.toNat!, rat c) :: triples l
  | _ => []

/-- Nodes strictly after the root on the path to `i`. -/
def tail (par : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, i, acc => if i = 0 then acc else tail par fuel (par i) (i :: acc)

def parse (s : String) : Cert.Data :=
  let L := (s.splitOn "\n").toArray
  let line := fun i => Data.words (L.getD i "")
  let nats := fun i => ((line i).map String.toNat!).toArray
  let rats := fun i => ((line i).map rat).toArray
  let n := (L.getD 0 "").toNat!
  let par := nats 1
  let h := rats 2
  let a := rats 3
  let q := rats 4
  let pi := rats 5
  let sc := rats 6
  let tails := (Array.range n).map fun i => tail (fun k => par.getD k 0) 20 i []
  { n := n
    par := fun k => par.getD k 0
    h := fun k => h.getD k 0
    a := fun k => a.getD k 0
    q := fun k => q.getD k 0
    pi := fun k => pi.getD k 0
    X := sc.getD (n - 1) 0
    sc := fun k => sc.getD k 0
    tails := fun k => tails.getD k []
    U := triples (line 7)
    C := triples (line 8)
    eps := triples (line 9)
    verts := (line 10).map String.toNat!
    tri := Data.rows (2 * n) (L.toList.drop 11) }

def law : Cert.Data := parse (include_str "../data/law_1363.txt")

theorem law_n : law.n = 368 := by native_decide

/-- Tree, signs, positivity of the Laplacian, and the polynomial identity. -/
theorem law_ok : law.ok = true := by native_decide

end Law1363
