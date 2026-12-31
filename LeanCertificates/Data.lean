import LeanCertificates.Power
import LeanCertificates.Laplacian

/-!
# Reading the exported integers

These parsers need no proof: every theorem below speaks about the parsed value itself.
-/

namespace Data

/-- Expand `offset weight` pairs with increasing offsets to a dense row of length `n`. -/
def dense : ℕ → ℕ → List (ℕ × ℤ) → List ℤ
  | 0, _, _ => []
  | n + 1, i, [] => 0 :: dense n (i + 1) []
  | n + 1, i, (k, w) :: l => if k = i then w :: dense n (i + 1) l else 0 :: dense n (i + 1) ((k, w) :: l)

def pairsOf : List String → List (ℕ × ℤ)
  | a :: b :: l => (a.toNat!, b.toInt!) :: pairsOf l
  | _ => []

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

def rows : ℕ → List String → Laplacian.Tri
  | 0, _ => []
  | n + 1, s :: l => dense n 0 (pairsOf (words s)) :: rows n l
  | n + 1, [] => dense n 0 [] :: rows n []

/-- First `n` binary digits after the point of `p/q < 1`. -/
def digits (q : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, p => decide (q ≤ 2 * p) :: digits q n (if q ≤ 2 * p then 2 * p - q else 2 * p)

end Data
