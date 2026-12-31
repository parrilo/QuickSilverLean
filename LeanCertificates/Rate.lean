import LeanCertificates.GD

/-!
# From a relaxed primitive and an expected leaf count to the rate

A random schedule is a finitely supported law: weights `p i` and lists `h i`.
`Good β d S` collects what the recursive construction must deliver at total mass `S`.
From it we condition on the length, pad with zero steps and obtain `O(T^{-γ})`, `γ = 1/β`.
-/

open scoped RealInnerProductSpace Gradient
open GD Finset

/-- The Euclidean space of dimension `n`. -/
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A finitely supported law on schedules. -/
structure Law where
  n : ℕ
  p : Fin n → ℝ
  h : Fin n → List ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  h_nonneg : ∀ i, ∀ t ∈ h i, 0 ≤ t

/-- The relaxed primitive `𝔼[E - 2 S f(Z) - (1-d) S² ‖∇f(Z)‖²] ≥ 0`, on every smooth convex
objective in every finite dimension and from every start. -/
def Law.Primitive (L : Law) (d S : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Eu n → ℝ) (xs : Eu n), SmoothConvex f xs → ∀ x : Eu n,
    0 ≤ ∑ i, L.p i * (energy f (∇ f) x (L.h i) - 2 * S * f (run (∇ f) x (L.h i))
      - (1 - d) * S ^ 2 * ‖∇ f (run (∇ f) x (L.h i))‖ ^ 2)

/-- What the recursion supplies at mass `S`: exact mass, the primitive, `2N-1` steps on a tree
with `N` leaves, and `𝔼 N ≤ K S^β - 10` before conditioning. -/
def Good (K β d S : ℝ) : Prop :=
  ∃ (L : Law) (N : Fin L.n → ℕ), (∀ i, (L.h i).sum = S) ∧ L.Primitive d S ∧
    (∀ i, (L.h i).length + 1 ≤ 2 * N i) ∧ ∑ i, L.p i * (N i : ℝ) ≤ K * S ^ β - 10

/-- The raw law satisfies `2 S 𝔼[f(Z) - f*] ≤ ‖x₀ - x*‖²`. -/
theorem Law.gap (L : Law) {d S : ℝ} (hd : d ≤ 1) (hm : ∀ i, (L.h i).sum = S)
    (hP : L.Primitive d S) {n : ℕ} {f : Eu n → ℝ} {xs : Eu n} (H : SmoothConvex f xs)
    (x : Eu n) :
    2 * S * ∑ i, L.p i * (f (run (∇ f) x (L.h i)) - f xs) ≤ ‖x - xs‖ ^ 2 := by
  have h1 := hP n f xs H x
  have h2 : ∀ i, L.p i * (energy f (∇ f) x (L.h i) - 2 * S * f (run (∇ f) x (L.h i))
      - (1 - d) * S ^ 2 * ‖∇ f (run (∇ f) x (L.h i))‖ ^ 2)
      ≤ L.p i * ‖x - xs‖ ^ 2 - 2 * S * (L.p i * (f (run (∇ f) x (L.h i)) - f xs)) := by
    intro i
    have h3 := upper_nonneg f (∇ f) H.support xs (L.h i) (L.h_nonneg i) x
    rw [hm i] at h3
    have h4 : 0 ≤ (1 - d) * S ^ 2 * ‖∇ f (run (∇ f) x (L.h i))‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
    have h5 : energy f (∇ f) x (L.h i) - 2 * S * f (run (∇ f) x (L.h i))
        - (1 - d) * S ^ 2 * ‖∇ f (run (∇ f) x (L.h i))‖ ^ 2
        ≤ ‖x - xs‖ ^ 2 - 2 * S * (f (run (∇ f) x (L.h i)) - f xs) := by
      nlinarith [sq_nonneg ‖run (∇ f) x (L.h i) - xs‖]
    have := mul_le_mul_of_nonneg_left h5 (L.p_nonneg i)
    linarith
  have h6 := h1.trans (sum_le_sum fun i _ => h2 i)
  rw [sum_sub_distrib, ← sum_mul, L.p_sum, ← mul_sum] at h6
  linarith

/-- Append zero steps up to length `T`. -/
def pad (T : ℕ) (l : List ℝ) : List ℝ := l ++ List.replicate (T - l.length) 0

theorem pad_length {T : ℕ} {l : List ℝ} (h : l.length ≤ T) : (pad T l).length = T := by
  simp [pad]; omega

theorem run_pad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (x : E) (T : ℕ) (l : List ℝ) : run g x (pad T l) = run g x l := by
  rw [pad, run_append, run_replicate_zero]

/-- Condition on `N ≤ m` and pad. Markov's inequality makes acceptance at least one half,
so the nonnegative gap at most doubles. -/
theorem Law.condition (L : Law) (N : Fin L.n → ℕ) (m T : ℕ) (hT : 2 * m ≤ T + 1)
    (hlen : ∀ i, (L.h i).length + 1 ≤ 2 * N i)
    (hN : ∑ i, L.p i * (N i : ℝ) ≤ ((m : ℝ) + 1) / 2) :
    ∃ L' : Law, (∀ i, (L'.h i).length = T) ∧
      ∀ G : List ℝ → ℝ, (∀ l, 0 ≤ G l) → (∀ l, G (pad T l) = G l) →
        ∑ i, L'.p i * G (L'.h i) ≤ 2 * ∑ i, L.p i * G (L.h i) := by
  classical
  set A : ℝ := ∑ i, if N i ≤ m then L.p i else 0 with hA
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : 1 / 2 ≤ A := by
    have h1 : ∀ i, L.p i * ((m : ℝ) + 1) - (if N i ≤ m then L.p i else 0) * ((m : ℝ) + 1)
        ≤ L.p i * (N i : ℝ) := by
      intro i
      split_ifs with h
      · simpa using mul_nonneg (L.p_nonneg i) (Nat.cast_nonneg (N i))
      · have : (m : ℝ) + 1 ≤ N i := by exact_mod_cast Nat.lt_of_not_le h
        nlinarith [L.p_nonneg i]
    have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, L.p_sum, ← hA] at h2
    nlinarith
  have hApos : 0 < A := by linarith
  refine ⟨⟨L.n, fun i => (if N i ≤ m then L.p i else 0) / A,
    fun i => if N i ≤ m then pad T (L.h i) else List.replicate T 0, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    split_ifs
    · exact div_nonneg (L.p_nonneg i) hApos.le
    · simp
  · rw [← sum_div, ← hA, div_self hApos.ne']
  · intro i t ht
    split_ifs at ht
    · rcases List.mem_append.1 ht with h | h
      · exact L.h_nonneg i t h
      · rw [List.eq_of_mem_replicate h]
    · rw [List.eq_of_mem_replicate ht]
  · intro i
    dsimp only
    split_ifs with h
    · exact pad_length (by have := hlen i; omega)
    · simp
  · intro G hG hpad
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only
    split_ifs with h
    · rw [hpad, div_mul_eq_mul_div, div_le_iff₀ hApos]
      have := mul_nonneg (L.p_nonneg i) (hG (L.h i))
      nlinarith
    · simpa using mul_nonneg (L.p_nonneg i) (hG (L.h i))

/-- `𝔼[f(x_T) - f*] ≤ C ‖x₀ - x*‖² / T^γ` for some constant, every horizon `T ≥ 1` and a law of
nonnegative stepsizes that depends only on `T`. -/
def RandomizedGDRate (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → ∃ L : Law, (∀ i, (L.h i).length = T) ∧
    ∀ (n : ℕ) (f : Eu n → ℝ) (xs : Eu n), SmoothConvex f xs → ∀ x₀ : Eu n,
      ∑ i, L.p i * (f (run (∇ f) x₀ (L.h i)) - f xs) ≤ C * ‖x₀ - xs‖ ^ 2 / (T : ℝ) ^ γ

/-- The law that never moves. -/
def zeroLaw (T : ℕ) : Law where
  n := 1
  p := fun _ => 1
  h := fun _ => List.replicate T 0
  p_nonneg := fun _ => zero_le_one
  p_sum := by simp
  h_nonneg := fun _ t ht => by rw [List.eq_of_mem_replicate ht]

/-- What the endgame uses at mass `S`: the gap bound and the expected count. -/
def GapLaw (K β S : ℝ) : Prop :=
  ∃ (L : Law) (N : Fin L.n → ℕ), (∀ (n : ℕ) (f : Eu n → ℝ) (xs : Eu n), SmoothConvex f xs →
      ∀ x : Eu n, 2 * S * ∑ i, L.p i * (f (run (∇ f) x (L.h i)) - f xs) ≤ ‖x - xs‖ ^ 2) ∧
    (∀ i, (L.h i).length + 1 ≤ 2 * N i) ∧ ∑ i, L.p i * (N i : ℝ) ≤ K * S ^ β - 10

/-- **Endgame.** If the recursion delivers a law with a gap bound at every mass `S ≥ Q`, then
randomized gradient descent attains exponent `γ`. -/
theorem rate_of_gap {K γ Q : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (H : ∀ S, Q ≤ S → GapLaw K (1 / γ) S) : RandomizedGDRate γ := by
  -- beyond `T₀` the mass below exceeds `Q`
  set c : ℝ := 4 * K with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (c * (max Q 1) ^ (1 / γ))
  have hQ1 : (0 : ℝ) < max Q 1 := lt_max_of_lt_right one_pos
  refine ⟨c ^ γ + ((T₀ : ℝ) + 1) ^ γ, by positivity, fun T hT => ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hTγ : 0 < (T : ℝ) ^ γ := Real.rpow_pos_of_pos hTpos γ
  by_cases hlarge : T₀ ≤ T
  · -- large horizons
    set m : ℕ := (T + 1) / 2 with hm
    have hm1 : 2 * m ≤ T + 1 := by omega
    have hm2 : (T : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : T ≤ 2 * m)
    set r : ℝ := (((m : ℝ) + 1) / 2 + 10) / K with hr
    have hrT : (T : ℝ) / c ≤ r := by
      rw [hr, hc, div_le_div_iff₀ (by positivity) hK]
      nlinarith
    have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hrT
    set S : ℝ := r ^ γ with hS
    have hSpos : 0 < S := Real.rpow_pos_of_pos hrpos γ
    have hSβ : S ^ (1 / γ) = r := by
      rw [hS, ← Real.rpow_mul hrpos.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
    have hTS : (T : ℝ) ^ γ / c ^ γ ≤ S := by
      rw [← Real.div_rpow hTpos.le hcpos.le]
      exact Real.rpow_le_rpow (by positivity) hrT hγ.le
    have hQS : Q ≤ S := by
      have h1 : (max Q 1) ^ (1 / γ) ≤ (T : ℝ) / c := by
        rw [le_div_iff₀ hcpos, mul_comm]
        exact hT₀.trans (by exact_mod_cast hlarge)
      have h2 : max Q 1 ≤ ((T : ℝ) / c) ^ γ := by
        have := Real.rpow_le_rpow (by positivity) h1 hγ.le
        rwa [← Real.rpow_mul hQ1.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at this
      exact (le_max_left _ _).trans (h2.trans (Real.rpow_le_rpow (by positivity) hrT hγ.le))
    obtain ⟨L, N, hgap, hlen, hN⟩ := H S hQS
    have hN' : ∑ i, L.p i * (N i : ℝ) ≤ ((m : ℝ) + 1) / 2 := by
      refine hN.trans (le_of_eq ?_)
      rw [hSβ, hr]; field_simp; ring
    obtain ⟨L', hL', hcond⟩ := L.condition N m T hm1 hlen hN'
    refine ⟨L', hL', fun n f xs Hf x₀ => ?_⟩
    have h1 := hcond (fun l => f (run (∇ f) x₀ l) - f xs)
      (fun l => sub_nonneg.2 (Hf.isMin _)) (fun l => by simp only [run_pad])
    have h2 := hgap n f xs Hf x₀
    have h3 : S * ∑ i, L'.p i * (f (run (∇ f) x₀ (L'.h i)) - f xs) ≤ ‖x₀ - xs‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hSpos.le
      linarith
    have h0 : 0 ≤ ∑ i, L'.p i * (f (run (∇ f) x₀ (L'.h i)) - f xs) :=
      sum_nonneg fun i _ => mul_nonneg (L'.p_nonneg i) (sub_nonneg.2 (Hf.isMin _))
    have hcγ : 0 < c ^ γ := Real.rpow_pos_of_pos hcpos γ
    rw [le_div_iff₀ hTγ]
    have h4 : (T : ℝ) ^ γ ≤ S * c ^ γ := (div_le_iff₀ hcγ).1 hTS
    have h5 := mul_le_mul_of_nonneg_left h4 h0
    have h6 := mul_le_mul_of_nonneg_right h3 hcγ.le
    have h7 : 0 ≤ ((T₀ : ℝ) + 1) ^ γ * ‖x₀ - xs‖ ^ 2 := by positivity
    nlinarith
  · -- small horizons: do not move
    refine ⟨zeroLaw T, fun i => by simp [zeroLaw], fun n f xs Hf x₀ => ?_⟩
    have h1 := Hf.gap_le x₀
    have h2 : (T : ℝ) ^ γ ≤ ((T₀ : ℝ) + 1) ^ γ := by
      refine Real.rpow_le_rpow hTpos.le ?_ hγ.le
      have : (T : ℝ) ≤ T₀ := by exact_mod_cast (Nat.lt_of_not_le hlarge).le
      linarith
    have hcγ : 0 < c ^ γ := Real.rpow_pos_of_pos hcpos γ
    change ∑ _i : Fin 1, (1 : ℝ) * (f (run (∇ f) x₀ (List.replicate T 0)) - f xs) ≤ _
    rw [Fin.sum_univ_one, one_mul, run_replicate_zero, le_div_iff₀ hTγ]
    have h3 : 0 ≤ f x₀ - f xs := sub_nonneg.2 (Hf.isMin _)
    nlinarith [sq_nonneg ‖x₀ - xs‖, mul_le_mul h1 h2 hTγ.le (sq_nonneg ‖x₀ - xs‖)]

/-- The endgame for laws of exact mass. -/
theorem rate_of_good {K γ d Q : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hd : d ≤ 1)
    (H : ∀ S, Q ≤ S → Good K (1 / γ) d S) : RandomizedGDRate γ :=
  rate_of_gap hK hγ fun S hS => by
    obtain ⟨L, N, hmass, hP, hlen, hN⟩ := H S hS
    exact ⟨L, N, fun n f xs Hf x => L.gap hd hmass hP Hf x, hlen, hN⟩
