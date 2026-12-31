import LeanCertificates.Smooth
import LeanCertificates.Recursion
import LeanCertificates.Power

/-!
# Deterministic templates for small blocks

`Tpl N B`: every mass `S ≤ B` has a schedule of `2N-1` steps with the primitive.
-/

open scoped RealInnerProductSpace Gradient
open GD

namespace Tpl

set_option linter.dupNamespace false

def Tpl (N : ℕ) (B : ℝ) : Prop := ∀ S, 0 < S → S ≤ B → ∃ l : List ℝ, (∀ t ∈ l, 0 ≤ t) ∧
  l.sum = S ∧ l.length + 1 = 2 * N ∧ ∀ (m : ℕ) (f : Eu m → ℝ) (xs : Eu m),
    SmoothConvex f xs → ∀ x : Eu m, 0 ≤ prim f (∇ f) x S l

theorem one : Tpl 1 1 := fun S h0 h1 =>
  ⟨[S], by simpa using h0.le, by simp, by simp, fun _ _ _ H x => prim_step H x h0.le h1⟩

theorem join {N M : ℕ} {L R B : ℝ} (h₁ : Tpl N L) (h₂ : Tpl M R) (hL : 0 < L) (hR : 0 < R)
    (hB : L + R ≤ B) (hle : B * (B - L - R) ≤ L * R) : Tpl (N + M) B := by
  intro S h0 hS
  have hB0 : 0 < B := by linarith
  have ha : 0 < L / B := div_pos hL hB0
  have hb : 0 < R / B := div_pos hR hB0
  have small : ∀ T, 0 ≤ T → S * (T / B) ≤ T := fun T hT => by
    rw [mul_div_assoc', div_le_iff₀ hB0, mul_comm]
    exact mul_le_mul_of_nonneg_left hS hT
  obtain ⟨l₁, n₁, m₁, c₁, p₁⟩ := h₁ (S * (L / B)) (mul_pos h0 ha) (small L hL.le)
  obtain ⟨l₂, n₂, m₂, c₂, p₂⟩ := h₂ (S * (R / B)) (mul_pos h0 hb) (small R hR.le)
  have hh : 0 ≤ (B - L - R) / B := div_nonneg (by linarith) hB0.le
  have hsum : L / B + (B - L - R) / B + R / B = 1 := by field_simp; ring
  refine ⟨l₁ ++ (S * ((B - L - R) / B)) :: l₂, ?_, ?_, ?_, fun m f xs H x => ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact n₁ t h
    · rcases List.mem_cons.1 h with rfl | h
      · exact mul_nonneg h0.le hh
      · exact n₂ t h
  · rw [List.sum_append, List.sum_cons, m₁, m₂]
    linear_combination S * hsum
  · simp only [List.length_append, List.length_cons]; omega
  · refine prim_join H x h0 ha hb hh hsum ?_ l₁ l₂ n₂ m₂ (p₁ m f xs H x) (p₂ m f xs H _)
    rw [div_mul_div_comm, div_le_div_iff₀ hB0 (by positivity)]
    nlinarith

/-- Masses of the balanced templates, in units of `2^-48`. -/
def step (T : Array ℕ) (n : ℕ) : ℕ :=
  let l := T.getD (n / 2) 0
  let r := T.getD (n - n / 2) 0
  (l + r + Nat.sqrt ((l + r) ^ 2 + 4 * l * r)) / 2

def table : ℕ → Array ℕ → Array ℕ
  | 0, T => T
  | k + 1, T => table k (T.push (step T T.size))

def masses : Array ℕ := table 255 #[0, 2 ^ 48]

def mass (n : ℕ) : ℚ := masses.getD n 0 / 2 ^ 48

def tableOk : Bool := decide (mass 1 = 1) && (List.range 255).all fun i =>
  let n := i + 2
  let l := mass (n / 2)
  let r := mass (n - n / 2)
  decide (0 < l ∧ 0 < r ∧ l + r ≤ mass n ∧ mass n * (mass n - l - r) ≤ l * r)

theorem tableOk_true : tableOk = true := by native_decide

theorem tpl_mass (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 256) : Tpl n (mass n) := by
  have hok := tableOk_true
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hok
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 1
    · subst hn; rw [hok.1]; simpa using one
    · have h := hok.2 (n - 2) (by omega)
      rw [show n - 2 + 2 = n by omega] at h
      have := join (B := (mass n : ℝ)) (ih (n / 2) (by omega) (by omega) (by omega))
        (ih (n - n / 2) (by omega) (by omega) (by omega))
        (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
        (by exact_mod_cast h.2.2.2)
      rwa [show n / 2 + (n - n / 2) = n by omega] at this

end Tpl
