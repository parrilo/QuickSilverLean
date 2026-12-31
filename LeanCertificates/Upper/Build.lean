import LeanCertificates.Upper.Join
import LeanCertificates.Smooth

/-!
# The law of a rule

All internal calls are drawn, then a stop is chosen and the schedule along its path is read off.
-/

open scoped RealInnerProductSpace
open Finset GD

namespace Rec

/-- Weighted list of joint draws. -/
def jl (C : ℕ → WLaw) : List ℕ → Draws → List (ℝ × Draws)
  | [], ω => [(1, ω)]
  | k :: ks, ω => (C k).flatMap fun a =>
      (jl C ks (Function.update ω k a.2)).map fun p => (a.1 * p.1, p.2)

theorem jl_sum (C : ℕ → WLaw) (ks : List ℕ) (Φ : Draws → ℝ) (ω : Draws) :
    ((jl C ks ω).map fun p => p.1 * Φ p.2).sum = joint C ks Φ ω := by
  induction ks generalizing ω with
  | nil => simp [jl, joint]
  | cons k ks ih =>
    simp only [jl]
    show _ = ex (C k) fun d => joint C ks Φ (Function.update ω k d)
    induction C k with
    | nil => simp
    | cons a L ihL =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ihL, ex_cons, ← ih,
        List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]

theorem jl_mem {C : ℕ → WLaw} {ks : List ℕ} {ω : Draws} (hn : ks.Nodup)
    (h0 : ∀ k ∈ ks, ∀ a ∈ C k, 0 ≤ a.1) {p : ℝ × Draws} (hp : p ∈ jl C ks ω) :
    0 ≤ p.1 ∧ Possible C ks p.2 ∧ ∀ k ∉ ks, p.2 k = ω k := by
  induction ks generalizing ω p with
  | nil => simp only [jl, List.mem_singleton] at hp; subst hp; simp [Possible]
  | cons k ks ih =>
    simp only [jl, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨a, ha, q, hq, rfl⟩ := hp
    obtain ⟨hk, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨i1, i2, i3⟩ := ih hn (fun j hj => h0 j (by simp [hj])) hq
    refine ⟨mul_nonneg (h0 k (by simp) a ha) i1, fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨a, ha, by rw [i3 _ hk, Function.update_self]⟩
      · exact i2 j hj
    · simp only [List.mem_cons, not_or] at hj
      rw [i3 j hj.2, Function.update_of_ne hj.1]

section Path
variable (par : ℕ → ℕ) (h : ℕ → ℝ) (S : ℝ)

/-- Schedule and count along the path from the first call to call `k`. -/
def path (ω : Draws) (k : ℕ) : Draw :=
  if _h : par k < k then
    ((path ω (par k)).1 ++ S * h k :: (ω k).1, (path ω (par k)).2 + (ω k).2)
  else ω k
termination_by k

theorem path_eq (ω : Draws) {k : ℕ} (hk : par k < k) : path par h S ω k
    = ((path par h S ω (par k)).1 ++ S * h k :: (ω k).1,
      (path par h S ω (par k)).2 + (ω k).2) := by
  rw [path, dite_eq_left hk]

theorem path_zero (ω : Draws) {k : ℕ} (hk : ¬ par k < k) : path par h S ω k = ω k := by
  rw [path, dite_eq_right hk]

end Path

/-- Law of the words that stop at `i` with probability `Q i`, take a step `H i` and draw a last
call from `T i`. -/
def build (D : Geo) (S : ℝ) (C : ℕ → WLaw) (Q H : ℕ → ℝ) (T : ℕ → WLaw) : WLaw :=
  (jl C (0 :: List.range' 1 (D.n - 1)) fun _ => ([], 0)).flatMap fun p =>
    (List.range D.n).flatMap fun i => (T i).map fun e =>
      (p.1 * Q i * e.1, ((path D.par D.h S p.2 i).1 ++ S * H i :: e.2.1,
        (path D.par D.h S p.2 i).2 + e.2.2))

theorem ex_flatMap {α : Type*} (l : List α) (g : α → WLaw) (φ : Draw → ℝ) :
    ex (l.flatMap g) φ = (l.map fun a => ex (g a) φ).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem ex_build (D : Geo) (S : ℝ) (C : ℕ → WLaw) (Q H : ℕ → ℝ) (T : ℕ → WLaw) (φ : Draw → ℝ) :
    ex (build D S C Q H T) φ = joint C (0 :: List.range' 1 (D.n - 1)) (fun ω =>
      ∑ i ∈ range D.n, Q i * ex (T i) fun e => φ ((path D.par D.h S ω i).1 ++ S * H i :: e.1,
        (path D.par D.h S ω i).2 + e.2)) fun _ => ([], 0) := by
  rw [build, ex_flatMap, ← jl_sum]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [ex_flatMap, show ∀ g : ℕ → ℝ, ∑ i ∈ range D.n, g i = ((List.range D.n).map g).sum from
    fun _ => rfl, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  induction T i with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, ex_cons, ih]; ring

/-- Structural facts about draws: nonnegative weights and steps, length controlled by the count. -/
structure Str (L : WLaw) : Prop where
  nonneg : ∀ a ∈ L, 0 ≤ a.1
  steps : ∀ a ∈ L, ∀ t ∈ a.2.1, 0 ≤ t
  len : ∀ a ∈ L, a.2.1.length + 1 ≤ 2 * a.2.2

theorem Str.append {L M : WLaw} (h : Str L) (h' : Str M) : Str (L ++ M) := by
  constructor <;> intro a ha <;> rcases List.mem_append.1 ha with ha | ha
  exacts [h.nonneg a ha, h'.nonneg a ha, h.steps a ha, h'.steps a ha, h.len a ha, h'.len a ha]

theorem ks_mem {n k : ℕ} (hn : 0 < n) : k ∈ 0 :: List.range' 1 (n - 1) ↔ k < n := by
  simp only [List.mem_cons, List.mem_range'_1]; omega

theorem ks_nodup (n : ℕ) : (0 :: List.range' 1 (n - 1)).Nodup := by
  refine List.nodup_cons.2 ⟨?_, List.nodup_range'⟩
  simp [List.mem_range'_1]

theorem build_str {D : Geo} (hD : D.Ok) {S : ℝ} (hS : 0 ≤ S) {C : ℕ → WLaw} {Q H : ℕ → ℝ}
    {T : ℕ → WLaw} (hC : ∀ k < D.n, Str (C k)) (hQ : ∀ i < D.n, 0 ≤ Q i)
    (hH : ∀ i < D.n, 0 ≤ H i) (hT : ∀ i < D.n, Str (T i)) : Str (build D S C Q H T) := by
  have hpath : ∀ ω, Possible C (0 :: List.range' 1 (D.n - 1)) ω → ∀ k < D.n,
      (∀ t ∈ (path D.par D.h S ω k).1, 0 ≤ t) ∧
      (path D.par D.h S ω k).1.length + 1 ≤ 2 * (path D.par D.h S ω k).2 := by
    intro ω hω k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨a, ha, e⟩ := hω k ((ks_mem hD.n0).2 hk)
      have s1 := (hC k hk).steps a ha
      have s2 := (hC k hk).len a ha
      rw [e] at s1 s2
      by_cases hp : D.par k < k
      · obtain ⟨i1, i2⟩ := ih _ hp (by omega)
        rw [path_eq _ _ _ _ hp]
        refine ⟨fun t ht => ?_, by simp only [List.length_append, List.length_cons]; omega⟩
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with ht | rfl | ht
        exacts [i1 t ht, mul_nonneg hS (hD.h0 k hk), s1 t ht]
      · rw [path_zero _ _ _ _ hp]; exact ⟨s1, s2⟩
  have key : ∀ x ∈ build D S C Q H T, ∃ p ∈ jl C (0 :: List.range' 1 (D.n - 1))
      (fun _ => ([], 0)), ∃ i < D.n, ∃ e ∈ T i, x = (p.1 * Q i * e.1,
        ((path D.par D.h S p.2 i).1 ++ S * H i :: e.2.1, (path D.par D.h S p.2 i).2 + e.2.2)) := by
    intro x hx
    simp only [build, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨p, hp, i, hi, e, he, rfl⟩ := hx
    exact ⟨p, hp, i, hi, e, he, rfl⟩
  have hj := fun p hp => jl_mem (ω := fun _ => ([], 0)) (p := p) (ks_nodup D.n)
    (fun k hk => (hC k ((ks_mem hD.n0).1 hk)).nonneg) hp
  constructor
  · intro x hx
    obtain ⟨p, hp, i, hi, e, he, rfl⟩ := key x hx
    exact mul_nonneg (mul_nonneg (hj p hp).1 (hQ i hi)) ((hT i hi).nonneg e he)
  · intro x hx t ht
    obtain ⟨p, hp, i, hi, e, he, rfl⟩ := key x hx
    simp only [List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    exacts [(hpath _ (hj p hp).2.1 i hi).1 t ht, mul_nonneg hS (hH i hi), (hT i hi).steps e he t ht]
  · intro x hx
    obtain ⟨p, hp, i, hi, e, he, rfl⟩ := key x hx
    have h1 := (hpath _ (hj p hp).2.1 i hi).2
    have h2 := (hT i hi).len e he
    simp only [List.length_append, List.length_cons]; omega

/-- Summation along paths. `w` is the visit weight. -/
theorem tree_sum {n : ℕ} {par : ℕ → ℕ} (hp : ∀ k, 1 ≤ k → k < n → par k < k) {w Q : ℕ → ℝ}
    (hn : 0 < n) (hw : ∀ k < n, w k = Q k + ∑ j ∈ Ico 1 n, if par j = k then w j else 0)
    (P X : ℕ → ℝ) (h0 : P 0 = X 0) (hP : ∀ k, 1 ≤ k → k < n → P k = P (par k) + X k) :
    ∑ i ∈ range n, Q i * P i = ∑ k ∈ range n, w k * X k := by
  have r0 : ∀ g : ℕ → ℝ, ∑ k ∈ range n, g k = g 0 + ∑ k ∈ Ico 1 n, g k := by
    intro g; rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]
  have h1 : ∑ i ∈ range n, Q i * P i
      = ∑ i ∈ range n, w i * P i - ∑ j ∈ Ico 1 n, w j * P (par j) := by
    have : ∀ i ∈ range n, Q i * P i
        = w i * P i - ∑ j ∈ Ico 1 n, if par j = i then w j * P (par j) else 0 := by
      intro i hi
      rw [hw i (mem_range.1 hi), add_mul, sum_mul]
      have : ∀ j ∈ Ico 1 n, (if par j = i then w j else 0) * P i
          = if par j = i then w j * P (par j) else 0 := by
        intro j _; split_ifs with h
        · rw [h]
        · ring
      rw [sum_congr rfl this]; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨j1, j2⟩ := mem_Ico.1 hj
    rw [sum_ite_eq, ite_eq_left]
    have := hp j j1 j2
    exact mem_range.2 (by omega)
  rw [h1, r0 fun i => w i * P i, r0 fun k => w k * X k, h0, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨k1, k2⟩ := mem_Ico.1 hk
  rw [hP k k1 k2]; ring

/-! ### Energy, output, length and count along a path -/

section Val
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (g : E → E)
  (D : Geo) (S : ℝ) (x : E)

/-- Scaled objective, gradient, energy and output of a schedule. -/
def sF : E → ℝ := fun v => S * f v
def sG : E → E := fun v => S • g v
def sE : E → Draw → ℝ := fun s d => energy f g s d.1
def sO : E → Draw → E := fun s d => run g s d.1

theorem run_path (_hD : D.Ok) (ω : Draws) (k : ℕ) (hk : k < D.n) :
    run g x (path D.par D.h S ω k).1 = nd D.par D.h (sG g S) (sO g) x ω k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hp : D.par k < k
    · have e : nd D.par D.h (sG g S) (sO g) x ω k
          = sO g (st D.par D.h (sG g S) (sO g) x ω k) (ω k) := rfl
      rw [path_eq _ _ _ _ hp, run_append, ih _ hp (by omega), e, st_eq _ _ _ _ _ _ hp]
      simp only [run, sO, sG, smul_smul, mul_comm]
    · rw [path_zero _ _ _ _ hp, nd, st, dite_eq_right hp]; rfl

theorem energy_path (hD : D.Ok) (ω : Draws) (k : ℕ) (h1 : 1 ≤ k) (hk : k < D.n) :
    energy f g x (path D.par D.h S ω k).1 = energy f g x (path D.par D.h S ω (D.par k)).1
      + (sE f g (st D.par D.h (sG g S) (sO g) x ω k) (ω k)
        + (2 * D.h k * sF f S (nd D.par D.h (sG g S) (sO g) x ω (D.par k))
          - D.h k ^ 2 * ‖sG g S (nd D.par D.h (sG g S) (sO g) x ω (D.par k))‖ ^ 2)) := by
  have hp := hD.par_lt k h1 hk
  rw [path_eq _ _ _ _ hp, energy_append, run_path g D S x hD ω _ (by omega), st_eq _ _ _ _ _ _ hp]
  simp only [energy, sE, sF, sG, smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [mul_comm (D.h k) S]; ring

theorem root_path (_hD : D.Ok) (ω : Draws) : path D.par D.h S ω 0 = ω 0 :=
  path_zero _ _ _ _ (by omega)

end Val

end Rec
