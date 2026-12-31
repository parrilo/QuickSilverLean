import LeanCertificates.Upper.Fam

/-!
# One application of a rule, and retries

`step_lab` is the inequality, `step_add` the expectation of additive statistics (total length and
count) and `step_prob` the law of the returned index. `retry` iterates a rule with a finite number
of attempts; the influence of the fallback decays geometrically.
-/

open scoped RealInnerProductSpace Gradient
open Finset GD

namespace Rec

variable {D : Geo} {ρ : ℕ → Fin 2 → ℝ} {y l : Fin 2 → ℝ} {S t c : ℝ} {C T : ℕ → WLaw}
  {P : Fin 2 → WLaw}

/-- Children of a rule at size `S`. -/
structure Kids (D : Geo) (S : ℝ) (C T : ℕ → WLaw) (d t' c' db tb cb : ℕ → ℝ) : Prop where
  first : Str (C 0)
  early : ∀ k, 1 ≤ k → k < D.n → Valid (D.a k * S) (d k) (t' k) (c' k) (C k)
  last : ∀ i < D.n, Valid (D.b i * S) (db i) (tb i) (cb i) (T i)

theorem step_str (hD : D.Ok) (hb : Bal D ρ y l) (hS : 0 ≤ S) (hC : ∀ k < D.n, Str (C k))
    (hT : ∀ i < D.n, Str (T i)) (hP : ∀ j, Str (P j)) (j : Fin 2) : Str (step D S C T ρ P j) :=
  (build_str hD hS hC (fun i hi => mul_nonneg (hD.q0 i hi) (hb.ρ0 i hi j)) hD.H0 hT).append
    (build_str hD hS hC hD.r0 hD.L0 fun _ _ => hP j)

/-- Both parts of the law of a rule, summed over the returned index. -/
theorem ex_step (φ : Fin 2 → Draw → ℝ) : ∑ j, ex (step D S C T ρ P j) (φ j)
    = joint C (0 :: List.range' 1 (D.n - 1)) (fun ω => ∑ j,
      ((∑ i ∈ range D.n, D.q i * ρ i j * ex (T i) fun e =>
          φ j ((path D.par D.h S ω i).1 ++ S * D.H i :: e.1, (path D.par D.h S ω i).2 + e.2))
        + ∑ i ∈ range D.n, D.r i * ex (P j) fun e =>
          φ j ((path D.par D.h S ω i).1 ++ S * D.L i :: e.1, (path D.par D.h S ω i).2 + e.2)))
      fun _ => ([], 0) := by
  simp only [Fin.sum_univ_two, step, ex_append, ex_build, joint_add]

theorem step_lab {m : Mult} {κ : ℕ → ℝ} {d t' c' db tb cb : ℕ → ℝ} {n : ℕ}
    {Q : (Atom → Eu n) → ℝ} {f : Eu n → ℝ} {xs : Eu n} (Hf : SmoothConvex f xs) (hS : 0 ≤ S)
    (hD : D.Ok) (hb : Bal D ρ y l) (hc : Cert (Eu n) D m Q κ)
    (hT : Transfer (Eu n) D m κ t c d t' c' db tb cb) (hK : Kids D S C T d t' c' db tb cb)
    (hP : Fam S y l t c P) (x Y : Eu n) :
    ex (C 0) (first (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) D t x Y (m.γ 0))
      ≤ ∑ j, ex (step D S C T ρ P j) fun e => pf (sF f S) (sG (∇ f) S) (y j) (l j) t c x
        (sE f (∇ f) x e) (sO (∇ f) x e) Y := by
  rw [ex_step (φ := fun j e => pf (sF f S) (sG (∇ f) S) (y j) (l j) t c x
        (sE f (∇ f) x e) (sO (∇ f) x e) Y)]
  have h1 := fun ω => words_sum (S := S) (f := f) hD hb T (fun i hi => (hK.last i hi).total) P
    hP.total t c x Y ω
  simp only at h1
  simp only [h1]
  show _ ≤ ex (C 0) (fun d => joint C (List.range' 1 (D.n - 1)) _
    (Function.update (fun _ => ([], 0)) 0 d))
  refine ex_mono hK.first.nonneg fun a _ => ?_
  have h2 := core (sF_support Hf hS) hD hc hT C T (fun k k1 k2 => (hK.early k k1 k2).block Hf)
    (fun i hi => (hK.last i hi).block Hf) x Y (Function.update (fun _ => ([], 0)) 0 a.2)
  rw [Function.update_self] at h2
  refine h2.trans (joint_mono_all (fun k hk => ?_) (fun ω => ?_) _)
  · rw [List.mem_range'_1] at hk
    exact (hK.early k hk.1 (by omega)).str.nonneg
  · refine le_add_of_nonneg_right (sum_nonneg fun i hi => mul_nonneg (hD.r0 i (mem_range.1 hi)) ?_)
    exact hP.lab n f xs Hf _ Y

/-- Additive statistics. -/
theorem step_add (hD : D.Ok) (hb : Bal D ρ y l) (hC : ∀ k, 1 ≤ k → k < D.n →
      ex (C k) (fun _ => 1) = 1) (hT : ∀ i < D.n, ex (T i) (fun _ => 1) = 1)
    (hP : ∑ j, ex (P j) (fun _ => 1) = 1) (φ : Draw → ℝ) (σ : ℝ → ℝ)
    (hφ : ∀ a b : Draw, ∀ h, φ (a.1 ++ h :: b.1, a.2 + b.2) = φ a + σ h + φ b) :
    ∑ j, ex (step D S C T ρ P j) φ = ex (C 0) φ + ex (C 0) (fun _ => 1) *
      ((∑ k ∈ Ico 1 D.n, D.w k * (ex (C k) φ + σ (S * D.h k)))
        + ∑ i ∈ range D.n, (D.q i * (σ (S * D.H i) + ex (T i) φ)
          + D.r i * (σ (S * D.L i) + ∑ j, ex (P j) φ))) := by
  rw [ex_step (φ := fun _ => φ)]
  set K := ∑ i ∈ range D.n, (D.q i * (σ (S * D.H i) + ex (T i) φ)
          + D.r i * (σ (S * D.L i) + ∑ j, ex (P j) φ)) with hK
  have h1 : ∀ ω : Draws, (∑ j : Fin 2, ((∑ i ∈ range D.n, D.q i * ρ i j * ex (T i) fun e =>
          φ ((path D.par D.h S ω i).1 ++ S * D.H i :: e.1, (path D.par D.h S ω i).2 + e.2))
        + ∑ i ∈ range D.n, D.r i * ex (P j) fun e =>
          φ ((path D.par D.h S ω i).1 ++ S * D.L i :: e.1, (path D.par D.h S ω i).2 + e.2)))
      = φ (ω 0) + ((∑ k ∈ Ico 1 D.n, D.w k * (φ (ω k) + σ (S * D.h k))) + K) := by
    intro ω
    simp only [hφ, ex_shift]
    have t1 := tree_sum hD.par_lt hD.n0 hb.visits (fun k => φ (path D.par D.h S ω k))
      (fun k => φ (ω k) + if k = 0 then 0 else σ (S * D.h k)) (by
        simp [root_path D S hD]) (fun k k1 k2 => by
        rw [ite_eq_right (by omega : ¬ k = 0), path_eq _ _ _ _ (hD.par_lt k k1 k2)]
        have := hφ (path D.par D.h S ω (D.par k)) (ω k) (S * D.h k)
        rw [this]; ring)
    have t2 : ∑ k ∈ range D.n, D.w k * (φ (ω k) + if k = 0 then 0 else σ (S * D.h k))
        = φ (ω 0) + ∑ k ∈ Ico 1 D.n, D.w k * (φ (ω k) + σ (S * D.h k)) := by
      rw [r0 hD.n0, hD.w_root, ite_eq_left rfl, add_zero, one_mul]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [ite_eq_right]; have := (mem_Ico.1 hk).1; omega
    rw [← add_assoc, ← t2, ← t1, hK, ← sum_add_distrib, sum_add_distrib, sum_comm,
      sum_comm (s := univ), ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have a1 := hb.ρ1 i hi
    simp only [Fin.sum_univ_two] at a1 hP ⊢
    rw [hT i hi]
    linear_combination (D.q i * (φ (path D.par D.h S ω i) + σ (S * D.H i) + ex (T i) φ)) * a1
      + (D.r i * (φ (path D.par D.h S ω i) + σ (S * D.L i))) * hP
  simp only [h1]
  have hm : ∀ k ∈ Ico 1 D.n, k ∈ 0 :: List.range' 1 (D.n - 1) := fun k hk =>
    (ks_mem hD.n0).2 (mem_Ico.1 hk).2
  have tot : ∀ j ∈ List.range' 1 (D.n - 1), ex (C j) (fun _ => 1) = 1 := fun j hj => by
    rw [List.mem_range'_1] at hj; exact hC j hj.1 (by omega)
  -- average over the later calls first
  show ex (C 0) (fun d => joint C (List.range' 1 (D.n - 1)) _ _) = _
  have h2 : ∀ d : Draw, joint C (List.range' 1 (D.n - 1)) (fun ω => φ (ω 0)
        + ((∑ k ∈ Ico 1 D.n, D.w k * (φ (ω k) + σ (S * D.h k))) + K))
        (Function.update (fun _ => ([], 0)) 0 d)
      = ((∑ k ∈ Ico 1 D.n, D.w k * (ex (C k) φ + σ (S * D.h k))) + K) + φ d := by
    intro d
    have e0 : joint C (List.range' 1 (D.n - 1)) (fun ω => φ (ω 0)) = fun ω => φ (ω 0) :=
      joint_drop tot fun k hk ω d => by
        rw [Function.update_of_ne]; rw [List.mem_range'_1] at hk; omega
    have ec : ∀ k : ℝ, joint C (List.range' 1 (D.n - 1)) (fun _ => k) = fun _ => k := fun k =>
      joint_drop tot fun _ _ _ _ => rfl
    simp only [joint_add, sum_Ico_list, joint_sum, joint_mul, e0, ec, Function.update_self]
    rw [add_comm]
    congr 3
    refine List.map_congr_left fun k hk => ?_
    rw [joint_coord List.nodup_range' hk fun j hj _ => tot j hj]
  simp only [h2]
  rw [ex_shift]; ring

theorem step_prob (_hD : D.Ok) (hC : ∀ k, 1 ≤ k → k < D.n → ex (C k) (fun _ => 1) = 1)
    (hT : ∀ i < D.n, ex (T i) (fun _ => 1) = 1) (j : Fin 2) :
    ex (step D S C T ρ P j) (fun _ => 1) = ex (C 0) (fun _ => 1) *
      ((∑ i ∈ range D.n, D.q i * ρ i j) + (∑ i ∈ range D.n, D.r i) * ex (P j) fun _ => 1) := by
  have hn : ∀ k : ℝ, joint C (0 :: List.range' 1 (D.n - 1)) (fun _ => k) (fun _ => ([], 0))
      = ex (C 0) (fun _ => 1) * k := by
    intro k
    show ex (C 0) (fun d => joint C (List.range' 1 (D.n - 1)) (fun _ => k) _) = _
    rw [joint_drop (fun j hj => by
      rw [List.mem_range'_1] at hj; exact hC j hj.1 (by omega)) fun _ _ _ _ => rfl, ex_const,
      mul_comm]
  rw [step, ex_append, ex_build, ex_build, hn, hn, ← sum_mul, ← mul_add]
  congr 2
  exact sum_congr rfl fun i hi => by rw [hT i (mem_range.1 hi), mul_one]

def cnt : Draw → ℝ := fun e => e.2

/-- One attempt keeps the guarantee. -/
theorem step_fam {m : Mult} {κ : ℕ → ℝ} {d t' c' db tb cb : ℕ → ℝ}
    {Q : ∀ n, (Atom → Eu n) → ℝ} (hS : 0 ≤ S) (hD : D.Ok) (hb : Bal D ρ y l)
    (hc : ∀ n, Cert (Eu n) D m (Q n) κ) (hT : ∀ n, Transfer (Eu n) D m κ t c d t' c' db tb cb)
    (hK : Kids D S C T d t' c' db tb cb) (h1 : ex (C 0) (fun _ => 1) = 1)
    (hm : ex (C 0) (fun e => e.1.sum) = D.a 0 * S)
    (h0 : ∀ (n : ℕ) (f : Eu n → ℝ) (xs : Eu n), SmoothConvex f xs → ∀ x Y : Eu n,
      0 ≤ ex (C 0) (first (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) D t x Y (m.γ 0)))
    (hP : Fam S y l t c P) : Fam S y l t c (step D S C T ρ P) := by
  have c1 : ∀ k, 1 ≤ k → k < D.n → ex (C k) (fun _ => 1) = 1 := fun k k1 k2 =>
    (hK.early k k1 k2).total
  have t1 : ∀ i < D.n, ex (T i) (fun _ => 1) = 1 := fun i hi => (hK.last i hi).total
  refine ⟨step_str hD hb hS (fun k hk => ?_) (fun i hi => (hK.last i hi).str) hP.str, ?_, ?_,
    fun n f xs Hf s Y => (h0 n f xs Hf s Y).trans (step_lab Hf hS hD hb (hc n) (hT n) hK hP s Y)⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    exacts [hK.first, (hK.early k h hk).str]
  · simp only [step_prob hD c1 t1, h1, one_mul]
    rw [sum_add_distrib, sum_comm, ← mul_sum, hP.total, mul_one, ← hb.one, sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i hi => by rw [← mul_sum, hb.ρ1 i (mem_range.1 hi), mul_one]
  · rw [step_add hD hb c1 t1 hP.total (fun e => e.1.sum) id (fun a b h => by
      simp only [List.sum_append, List.sum_cons, id]; ring), h1, hm, one_mul, hP.mean]
    simp only [step_prob hD c1 t1, h1, one_mul, id]
    set R := ∑ j, y j * ex (P j) fun _ => 1 with hR
    clear_value R
    have e1 : ∑ k ∈ Ico 1 D.n, D.w k * (ex (C k) (fun e => e.1.sum) + S * D.h k)
        = S * ((∑ k ∈ Ico 1 D.n, D.w k * D.a k) + ∑ k ∈ Ico 1 D.n, D.w k * D.h k) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [(hK.early k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2).mean]; ring
    have e2 : ∑ i ∈ range D.n, (D.q i * (S * D.H i + ex (T i) fun e => e.1.sum)
          + D.r i * (S * D.L i + S * R))
        = S * ((∑ i ∈ range D.n, (D.q i * (D.H i + D.b i - D.y i) + D.r i * D.L i))
          + (∑ i ∈ range D.n, D.q i * D.y i) + (∑ i ∈ range D.n, D.r i) * R) := by
      rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [(hK.last i (mem_range.1 hi)).mean]; ring
    have e3 : ∑ j, y j * ((∑ i ∈ range D.n, D.q i * ρ i j)
          + (∑ i ∈ range D.n, D.r i) * ex (P j) fun _ => 1)
        = (∑ i ∈ range D.n, D.q i * D.y i) + (∑ i ∈ range D.n, D.r i) * R := by
      have : ∑ i ∈ range D.n, D.q i * D.y i
          = ∑ i ∈ range D.n, D.q i * ∑ j, ρ i j * y j :=
        sum_congr rfl fun i hi => by rw [hb.y_eq i (mem_range.1 hi)]
      rw [this, hR]
      have e4 : ∑ i ∈ range D.n, D.q i * ∑ j, ρ i j * y j
          = y 0 * (∑ i ∈ range D.n, D.q i * ρ i 0) + y 1 * ∑ i ∈ range D.n, D.q i * ρ i 1 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [Fin.sum_univ_two]; ring
      rw [e4, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    rw [e1, e2, e3]
    have hsz := hb.size
    rw [r0 hD.n0 fun k => D.w k * D.a k, hD.w_root] at hsz
    linear_combination S * hsz

/-- **Retries.** From any valid fallback, enough attempts bring the expected count and the law of
the returned index within `ε` of the values for unlimited retries. -/
theorem retry {m : Mult} {κ : ℕ → ℝ} {d t' c' db tb cb : ℕ → ℝ}
    {Q : ∀ n, (Atom → Eu n) → ℝ} (hS : 0 ≤ S) (hD : D.Ok) (hb : Bal D ρ y l)
    (hc : ∀ n, Cert (Eu n) D m (Q n) κ) (hT : ∀ n, Transfer (Eu n) D m κ t c d t' c' db tb cb)
    (hK : Kids D S C T d t' c' db tb cb) (h1 : ex (C 0) (fun _ => 1) = 1)
    (hm : ex (C 0) (fun e => e.1.sum) = D.a 0 * S)
    (h0 : ∀ (n : ℕ) (f : Eu n → ℝ) (xs : Eu n), SmoothConvex f xs → ∀ x Y : Eu n,
      0 ≤ ex (C 0) (first (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) D t x Y (m.γ 0)))
    (hP : Fam S y l t c P) (hR : ∑ i ∈ range D.n, D.r i < 1) (A : ℝ)
    (hA : (∑ k ∈ range D.n, D.w k * ex (C k) cnt) + (∑ i ∈ range D.n, D.q i * ex (T i) cnt)
      ≤ A * (1 - ∑ i ∈ range D.n, D.r i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P' : Fin 2 → WLaw, Fam S y l t c P' ∧ ∑ j, ex (P' j) cnt ≤ A + ε ∧
      ∀ j, ex (P' j) (fun _ => 1) * (1 - ∑ i ∈ range D.n, D.r i)
        ≤ (∑ i ∈ range D.n, D.q i * ρ i j) + ε := by
  set R := ∑ i ∈ range D.n, D.r i with hRdef
  have hR0 : 0 ≤ R := sum_nonneg fun i hi => hD.r0 i (mem_range.1 hi)
  set W : ℝ := |∑ j, ex (P j) cnt - A| + 2 with hW
  have hWp : 0 < W := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hWp) hR
  have c1 : ∀ k, 1 ≤ k → k < D.n → ex (C k) (fun _ => 1) = 1 := fun k k1 k2 =>
    (hK.early k k1 k2).total
  have t1 : ∀ i < D.n, ex (T i) (fun _ => 1) = 1 := fun i hi => (hK.last i hi).total
  have key : ∀ n : ℕ, ∃ P' : Fin 2 → WLaw, Fam S y l t c P' ∧
      ∑ j, ex (P' j) cnt ≤ A + R ^ n * W ∧ ∀ j, ex (P' j) (fun _ => 1) * (1 - R)
        ≤ (∑ i ∈ range D.n, D.q i * ρ i j) + R ^ n * W := by
    intro n
    induction n with
    | zero =>
      refine ⟨P, hP, ?_, fun j => ?_⟩
      · have := le_abs_self (∑ j, ex (P j) cnt - A)
        rw [pow_zero, one_mul]; linarith
      · have hj : ex (P j) (fun _ => 1) ≤ 1 := by
          refine le_of_le_of_eq ?_ hP.total
          refine single_le_sum (f := fun j => ex (P j) fun _ => 1) (fun j _ => ?_) (mem_univ j)
          have := ex_mono (L := P j) (φ := fun _ => 0) (ψ := fun _ => 1) (hP.str j).nonneg
            fun _ _ => zero_le_one
          rwa [ex_const _ 0, zero_mul] at this
        have h2 : 0 ≤ ∑ i ∈ range D.n, D.q i * ρ i j := sum_nonneg fun i hi =>
          mul_nonneg (hD.q0 i (mem_range.1 hi)) (hb.ρ0 i (mem_range.1 hi) j)
        have h3 : 1 ≤ W := by have := abs_nonneg (∑ j, ex (P j) cnt - A); linarith
        rw [pow_zero, one_mul]; nlinarith
    | succ n ih =>
      obtain ⟨P', h1', h2', h3'⟩ := ih
      refine ⟨step D S C T ρ P', step_fam hS hD hb hc hT hK h1 hm h0 h1', ?_, fun j => ?_⟩
      · rw [step_add hD hb c1 t1 h1'.total cnt (fun _ => 0) (fun a b h => by
          simp only [cnt]; push_cast; ring), h1, one_mul]
        rw [r0 hD.n0 fun k => D.w k * ex (C k) cnt, hD.w_root, one_mul] at hA
        have e1 : ∑ i ∈ range D.n, (D.q i * (0 + ex (T i) cnt) + D.r i * (0 + ∑ j, ex (P' j) cnt))
            = (∑ i ∈ range D.n, D.q i * ex (T i) cnt) + R * ∑ j, ex (P' j) cnt := by
          rw [hRdef, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
        simp only [add_zero, e1]
        have := mul_le_mul_of_nonneg_left h2' hR0
        rw [pow_succ]; linarith
      · rw [step_prob hD c1 t1, h1, one_mul, ← hRdef]
        have := mul_le_mul_of_nonneg_left (h3' j) hR0
        rw [pow_succ]; linarith
  obtain ⟨P', a1, a2, a3⟩ := key n
  have hle : R ^ n * W ≤ ε := by
    have := (lt_div_iff₀ hWp).1 hn; exact this.le
  exact ⟨P', a1, by linarith, fun j => by linarith [a3 j]⟩

end Rec
