import Mathlib

/-!
# Removing a fixed loss with a finite prefix (LEAN.md item 4, prefix.md §1)

`T h` acts on payoffs, `T h₁ (T h₂ ⋯ z)` is the payoff of the list. A loss `C` that does not depend
on the list can be made arbitrarily small by replacing the average `L` with `L ∘ T_a`.
-/

namespace Lower

variable {Φ : Type*}

def act (T : ℝ → Φ → Φ) (l : List ℝ) (z : Φ) : Φ := l.foldr T z

theorem act_append (T : ℝ → Φ → Φ) (a b : List ℝ) (z : Φ) :
    act T (a ++ b) z = act T a (act T b z) := by simp [act]

/-- `ok` is the set of admissible steps, e.g. `[0,1]`. There is no bound on the list length. -/
theorem exists_prefix (T : ℝ → Φ → Φ) (z : Φ) (L : Φ → ℝ) (s : ℝ → ℝ) (ok : ℝ → Prop) {C : ℝ}
    (h : ∀ l : List ℝ, (∀ t ∈ l, ok t) → (l.map s).sum - C ≤ L (act T l z)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : List ℝ, (∀ t ∈ a, ok t) ∧ ∀ b : List ℝ, (∀ t ∈ b, ok t) →
      (b.map s).sum - δ ≤ L (act T a (act T b z)) - L (act T a z) := by
  let G : {l : List ℝ // ∀ t ∈ l, ok t} → ℝ := fun l => L (act T l.1 z) - (l.1.map s).sum
  have hb : BddBelow (Set.range G) := ⟨-C, by
    rintro _ ⟨l, rfl⟩
    have := h l.1 l.2
    simp only [G]; linarith⟩
  have : Nonempty {l : List ℝ // ∀ t ∈ l, ok t} := ⟨⟨[], by simp⟩⟩
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ l, G l) hδ)
  refine ⟨a.1, a.2, fun b hb' => ?_⟩
  have h1 := ciInf_le hb ⟨a.1 ++ b, fun t ht => (List.mem_append.1 ht).elim (a.2 t) (hb' t)⟩
  simp only [G, act_append, List.map_append, List.sum_append] at h1 ha
  linarith

end Lower
