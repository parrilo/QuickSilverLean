import LeanCertificates.Upper.Rule
import LeanCertificates.Main

/-!
# From rules to the rate

The fallback law, one step of the recursion for ordinary and for paired rules, the induction on
the size, and the endgame for laws whose total is right only in the mean.
-/

open scoped RealInnerProductSpace Gradient
open Finset GD

namespace Rec

/-! ### The fallback -/

/-- `n + 1` equal steps `s`, separated by zero steps. -/
def even (s : ℝ) : ℕ → List ℝ
  | 0 => [s]
  | n + 1 => s :: 0 :: even s n

theorem even_mem {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : ∀ t ∈ even s n, 0 ≤ t := by
  induction n with
  | zero => simp [even, hs]
  | succ n ih => simpa [even, hs] using ih

theorem even_sum (s : ℝ) (n : ℕ) : (even s n).sum = (n + 1) * s := by
  induction n with
  | zero => simp [even]
  | succ n ih => simp only [even, List.sum_cons, ih]; push_cast; ring

theorem even_length (s : ℝ) (n : ℕ) : (even s n).length = 2 * n + 1 := by
  induction n with
  | zero => simp [even]
  | succ n ih => simp only [even, List.length_cons, ih]; ring

theorem even_prim {m : ℕ} {f : Eu m → ℝ} {xs : Eu m} (H : SmoothConvex f xs) {s : ℝ} (h0 : 0 < s)
    (h1 : s ≤ 1) (n : ℕ) (x : Eu m) : 0 ≤ prim f (∇ f) x ((n + 1) * s) (even s n) := by
  induction n generalizing x with
  | zero => simpa [even] using prim_step H x h0.le h1
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hS : (0 : ℝ) < ((n + 1 : ℕ) + 1) * s := by positivity
    have := prim_join H x (S := ((n + 1 : ℕ) + 1) * s) (a := 1 / ((n : ℝ) + 2))
      (b := ((n : ℝ) + 1) / ((n : ℝ) + 2)) (h := 0) hS (by positivity) (by positivity) le_rfl
      (by field_simp; ring) (by positivity) [s] (even s n) (even_mem h0.le n)
      (by rw [even_sum]; push_cast; field_simp; ring)
      (by
        have e : ((n + 1 : ℕ) + 1) * s * (1 / ((n : ℝ) + 2)) = s := by
          push_cast; field_simp; ring
        rw [e]; exact prim_step H x h0.le h1)
      (by
        have e : ((n + 1 : ℕ) + 1) * s * (((n : ℝ) + 1) / ((n : ℝ) + 2)) = (n + 1) * s := by
          push_cast; field_simp; ring
        rw [e]; exact ih _)
    simpa [even] using this

/-- A deterministic law of any positive size with allowance zero. -/
noncomputable def leaf (S : ℝ) : WLaw := [(1, (even (S / ⌈S⌉₊) (⌈S⌉₊ - 1), ⌈S⌉₊))]

theorem leaf_facts {S : ℝ} (hS : 0 < S) : 0 < ⌈S⌉₊ ∧ 0 < S / ⌈S⌉₊ ∧ S / ⌈S⌉₊ ≤ 1 ∧
    (((⌈S⌉₊ - 1 : ℕ) : ℝ) + 1) * (S / ⌈S⌉₊) = S := by
  have h0 : 0 < ⌈S⌉₊ := Nat.ceil_pos.2 hS
  have h1 : (0 : ℝ) < ⌈S⌉₊ := by exact_mod_cast h0
  refine ⟨h0, div_pos hS h1, (div_le_one h1).2 (Nat.le_ceil S), ?_⟩
  rw [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel]; field_simp

theorem leaf_str {S : ℝ} (hS : 0 < S) : Str (leaf S) := by
  obtain ⟨h0, h1, _, _⟩ := leaf_facts hS
  constructor <;> intro a ha <;> simp only [leaf, List.mem_singleton] at ha <;> subst ha
  · exact zero_le_one
  · exact even_mem h1.le _
  · simp only [even_length]; omega

theorem leaf_sum {S : ℝ} (hS : 0 < S) : ex (leaf S) (fun e => e.1.sum) = S := by
  obtain ⟨_, _, _, h3⟩ := leaf_facts hS
  simp [leaf, even_sum, h3]

theorem leaf_prim {S : ℝ} (hS : 0 < S) {m : ℕ} {f : Eu m → ℝ} {xs : Eu m} (H : SmoothConvex f xs)
    (x : Eu m) : 0 ≤ ex (leaf S) fun e => energy f (∇ f) x e.1 - 2 * S * f (run (∇ f) x e.1)
      - S ^ 2 * ‖∇ f (run (∇ f) x e.1)‖ ^ 2 := by
  obtain ⟨_, h1, h2, h3⟩ := leaf_facts hS
  have := even_prim H h1 h2 (⌈S⌉₊ - 1) x
  rw [h3] at this
  simpa [leaf, prim] using this

theorem leaf_cnt {S : ℝ} (hS : 0 ≤ S) : ex (leaf S) cnt ≤ S + 1 := by
  simpa [leaf, cnt] using (Nat.ceil_lt_add_one hS).le

theorem leaf_valid {S d t c : ℝ} (hS : 0 < S) (hd : 0 ≤ d) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Valid S d t c (leaf S) := by
  have h1 : ex (leaf S) (fun _ => 1) = 1 := by simp [leaf]
  refine ⟨leaf_str hS, h1, leaf_sum hS, fun m f xs H s y => ?_⟩
  have a1 := leaf_prim hS H s
  have a2 := (leaf_str hS).cmp_nonneg (S := S) (by rw [leaf_sum hS, h1, mul_one]) H s y
  simp only [leaf, ex_cons, ex_nil, one_mul, add_zero, lab] at a1 a2 ⊢
  have a3 := mul_nonneg ht a2
  generalize run (∇ f) s _ = Z at *
  have a4 : 0 ≤ d * (S ^ 2 * ‖∇ f Z‖ ^ 2) := by positivity
  have a5 : 0 ≤ c * ‖Z - y‖ ^ 2 := by positivity
  linarith

/-- A single law seen as a family. -/
def two (L : WLaw) : Fin 2 → WLaw := fun j => if j = 0 then L else []
def one' (L : WLaw) : Fin 2 → WLaw := fun j => if j = 0 then [] else L

theorem str_nil : Str [] := ⟨by simp, by simp, by simp⟩

/-- The fallback for a rule whose continuation `j` admits it. -/
theorem leaf_fam {S t c : ℝ} (hS : 0 < S) (ht : 0 ≤ t) (hc : 0 ≤ c) {y l : Fin 2 → ℝ}
    (h : (0 < y 0 ∧ l 0 ≤ y 0 ^ 2) ∨ (0 < y 1 ∧ l 1 ≤ y 1 ^ 2)) :
    ∃ P, Fam S y l t c P := by
  have key : ∀ j, 0 < y j → l j ≤ y j ^ 2 → ∀ (m : ℕ) (f : Eu m → ℝ) (xs : Eu m),
      SmoothConvex f xs → ∀ s Y : Eu m, 0 ≤ ex (leaf (S * y j)) fun e =>
        pf (sF f S) (sG (∇ f) S) (y j) (l j) t c s (sE f (∇ f) s e) (sO (∇ f) s e) Y := by
    intro j hy hl m f xs H s Y
    have h1 : ex (leaf (S * y j)) (fun _ => 1) = 1 := by simp [leaf]
    have a1 := leaf_prim (mul_pos hS hy) H s
    have a2 := (leaf_str (mul_pos hS hy)).cmp_nonneg (S := S * y j)
      (by rw [leaf_sum (mul_pos hS hy), h1, mul_one]) H s Y
    simp only [leaf, ex_cons, ex_nil, one_mul, add_zero] at a1 a2 ⊢
    have a3 := mul_nonneg ht a2
    simp only [pf, sF, sG, sE, sO, cmp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at a3 ⊢
    generalize run (∇ f) s _ = Z at *
    have a4 : 0 ≤ (y j ^ 2 - l j) * (S ^ 2 * ‖∇ f Z‖ ^ 2) :=
      mul_nonneg (sub_nonneg.2 hl) (by positivity)
    have a5 : 0 ≤ c * ‖Z - Y‖ ^ 2 := by positivity
    linarith
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨two (leaf (S * y 0)), fun j => ?_, ?_, ?_, fun m f xs H s Y => ?_⟩
    · unfold two; split_ifs
      exacts [leaf_str (mul_pos hS h1), str_nil]
    · simp [two, leaf]
    · have := leaf_sum (mul_pos hS h1)
      simp only [Fin.sum_univ_two, two]
      simp only [ite_true, one_ne_zero, ite_false, ex_nil, this, add_zero, mul_zero]
      simp [leaf]
    · simpa [Fin.sum_univ_two, two] using key 0 h1 h2 m f xs H s Y
  · refine ⟨one' (leaf (S * y 1)), fun j => ?_, ?_, ?_, fun m f xs H s Y => ?_⟩
    · unfold one'; split_ifs
      exacts [str_nil, leaf_str (mul_pos hS h1)]
    · simp [one', leaf]
    · have := leaf_sum (mul_pos hS h1)
      simp only [Fin.sum_univ_two, one']
      simp only [ite_true, one_ne_zero, ite_false, ex_nil, this, zero_add, mul_zero]
      simp [leaf]
    · simpa [Fin.sum_univ_two, one'] using key 1 h1 h2 m f xs H s Y

/-! ### Rules -/

/-- Everything checked about one tree, for all dimensions. -/
structure Tree (D : Geo) (ρ : ℕ → Fin 2 → ℝ) (y l : Fin 2 → ℝ) (t c γ₀ : ℝ)
    (d t' c' db tb cb : ℕ → ℝ) : Prop where
  ok : D.Ok
  bal : Bal D ρ y l
  cert : ∃ (m : Mult) (κ : ℕ → ℝ), m.γ 0 = γ₀ ∧ (∀ n, ∃ Q, Cert (Eu n) D m Q κ) ∧
    ∀ n, Transfer (Eu n) D m κ t c d t' c' db tb cb
  r1 : ∑ i ∈ range D.n, D.r i < 1

/-- The first call of an ordinary rule. -/
theorem first_ok {D : Geo} {S t γ₀ d : ℝ} {L : WLaw} (_hS : 0 ≤ S) (ht : 0 ≤ t)
    (hγ : γ₀ ≤ (1 - d) * D.a 0 ^ 2) (hL : Valid (D.a 0 * S) d 0 0 L) (n : ℕ) (f : Eu n → ℝ)
    (xs : Eu n) (H : SmoothConvex f xs) (x Y : Eu n) :
    0 ≤ ex L (first (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) D t x Y γ₀) := by
  have b := hL.block H
  have h1 := b.lab x Y
  have h2 := mul_nonneg ht (b.cmp x Y)
  rw [← ex_mul] at h2
  have h3 := add_nonneg h1 h2
  rw [← ex_add] at h3
  refine h3.trans (ex_le b.nonneg fun e => ?_)
  simp only [lab, first]
  have := mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖sG (∇ f) S (sO (∇ f) x e)‖)
  linarith

/-- Joining the members of a family whose members have the same request. -/
theorem Fam.valid {S d t c : ℝ} {P : Fin 2 → WLaw} (h : Fam S (fun _ => 1) (fun _ => 1 - d) t c P) :
    Valid S d t c (P 0 ++ P 1) := by
  have h1 := h.total; have h2 := h.mean
  simp only [Fin.sum_univ_two, one_mul] at h1 h2
  refine ⟨(h.str 0).append (h.str 1), by rw [ex_append, h1], by rw [ex_append, h2, h1, mul_one],
    fun m f xs H s y => ?_⟩
  have h3 := h.lab m f xs H s y
  rw [Fin.sum_univ_two] at h3
  rw [ex_append]
  refine h3.trans (le_of_eq (congrArg₂ _ ?_ ?_)) <;>
  · refine congrArg _ (funext fun e => ?_)
    simp only [Rec.lab, pf, sF, sG, sE, sO, Rec.cmp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

/-- A child law with its count. -/
def Kid (S β K : ℝ) (a d t c V : ℝ) : Prop :=
  ∃ L, Valid (a * S) d t c L ∧ ex L cnt ≤ K * (a * S) ^ β * V

theorem kid_scale {S β K a V : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a) :
    K * (a * S) ^ β * V = K * S ^ β * (a ^ β * V) := by
  rw [Real.mul_rpow ha hS]; ring

theorem choose_kids {n : ℕ} {P : ℕ → WLaw → Prop} (h : ∀ i < n, ∃ L, P i L) :
    ∃ C : ℕ → WLaw, ∀ i < n, P i (C i) := by
  classical
  exact ⟨fun i => if hi : i < n then (h i hi).choose else [], fun i hi => by
    simp only [hi, dite_true]; exact (h i hi).choose_spec⟩

/-- **An ordinary rule.** Work is compared per unit of `K S^β`. -/
theorem ordinary {D : Geo} {ρ : ℕ → Fin 2 → ℝ} {S β K d₀ t c γ₀ V : ℝ}
    {d t' c' db tb cb v vb : ℕ → ℝ} (hS : 0 < S) (hK : 0 < K) (hd : 0 ≤ d₀) (ht : 0 ≤ t)
    (hc : 0 ≤ c) (hR : Tree D ρ (fun _ => 1) (fun _ => 1 - d₀) t c γ₀ d t' c' db tb cb)
    (hγ : γ₀ ≤ (1 - d 0) * D.a 0 ^ 2) (h00 : t' 0 = 0 ∧ c' 0 = 0)
    (hC : ∀ k < D.n, Kid S β K (D.a k) (d k) (t' k) (c' k) (v k))
    (hT : ∀ i < D.n, Kid S β K (D.b i) (db i) (tb i) (cb i) (vb i))
    (hW : (∑ k ∈ range D.n, D.w k * (D.a k ^ β * v k))
      + ∑ i ∈ range D.n, D.q i * (D.b i ^ β * vb i) < V * (1 - ∑ i ∈ range D.n, D.r i)) :
    ∃ L, Valid S d₀ t c L ∧ ex L cnt ≤ K * S ^ β * V := by
  obtain ⟨hD, hb, ⟨m, κ, hm, hcert, htr⟩, hr⟩ := hR
  choose Q hQ using hcert
  obtain ⟨C, hC⟩ := choose_kids hC
  obtain ⟨T, hT⟩ := choose_kids hT
  have c0 := hC 0 hD.n0
  rw [h00.1, h00.2] at c0
  have hK' : Kids D S C T d t' c' db tb cb :=
    ⟨c0.1.str, fun k _ k2 => (hC k k2).1, fun i hi => (hT i hi).1⟩
  obtain ⟨P, hP⟩ := leaf_fam (y := fun _ => 1) (l := fun _ => 1 - d₀) hS ht hc
    (Or.inl ⟨one_pos, by simpa using hd⟩)
  set N := K * S ^ β with hN
  have hNp : 0 < N := mul_pos hK (Real.rpow_pos_of_pos hS β)
  set R := ∑ i ∈ range D.n, D.r i with hRdef
  set W := (∑ k ∈ range D.n, D.w k * (D.a k ^ β * v k))
      + ∑ i ∈ range D.n, D.q i * (D.b i ^ β * vb i) with hWdef
  have hR1 : 0 < 1 - R := sub_pos.2 hr
  have hA : (∑ k ∈ range D.n, D.w k * ex (C k) cnt) + (∑ i ∈ range D.n, D.q i * ex (T i) cnt)
      ≤ N * W / (1 - R) * (1 - R) := by
    rw [div_mul_cancel₀ _ hR1.ne', hWdef, mul_add, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun k hk => ?_) (sum_le_sum fun i hi => ?_)
    · have hk := mem_range.1 hk
      have := mul_le_mul_of_nonneg_left ((hC k hk).2) (hD.w0 k hk)
      rw [kid_scale hS.le (hD.a0 k hk)] at this
      exact this.trans (le_of_eq (by rw [hN]; ring))
    · have hi := mem_range.1 hi
      have := mul_le_mul_of_nonneg_left ((hT i hi).2) (hD.q0 i hi)
      rw [kid_scale hS.le (hD.b0 i hi)] at this
      exact this.trans (le_of_eq (by rw [hN]; ring))
  have hε : 0 < N * V - N * W / (1 - R) := by
    rw [sub_pos, div_lt_iff₀ hR1]
    exact (mul_lt_mul_of_pos_left hW hNp).trans_eq (by ring)
  obtain ⟨P', h1, h2, _⟩ := retry (ρ := ρ) (Q := Q) hS.le hD hb hQ htr hK' c0.1.total c0.1.mean
    (by rw [hm]; exact first_ok hS.le ht hγ c0.1) hP hr _ hA _ hε
  refine ⟨_, h1.valid, ?_⟩
  rw [ex_append, ← Fin.sum_univ_two (fun j => ex (P' j) cnt)]
  linarith

/-! ### Pairs -/

/-- The part of a continuation after its first call, at the law `P` of that call. -/
theorem tail_step {D : Geo} {ρ : ℕ → Fin 2 → ℝ} {S d₀ t c γ₀ : ℝ}
    {d t' c' db tb cb : ℕ → ℝ} (hS : 0 < S) (hd : 0 ≤ d₀) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hR : Tree D ρ (fun _ => 1) (fun _ => 1 - d₀) t c γ₀ d t' c' db tb cb)
    (hr0 : ∀ i < D.n, D.r i = 0) {C T : ℕ → WLaw}
    (hC : ∀ k, 1 ≤ k → k < D.n → Valid (D.a k * S) (d k) (t' k) (c' k) (C k))
    (hT : ∀ i < D.n, Valid (D.b i * S) (db i) (tb i) (cb i) (T i)) {L₀ : WLaw} (h0 : Str L₀) :
    ∃ L : WLaw, Str L ∧ ex L (fun _ => 1) = ex L₀ (fun _ => 1) ∧
      ex L (fun e => e.1.sum) = ex L₀ (fun e => e.1.sum) + ex L₀ (fun _ => 1) * (S * (1 - D.a 0)) ∧
      ex L cnt = ex L₀ cnt + ex L₀ (fun _ => 1) * ((∑ k ∈ Ico 1 D.n, D.w k * ex (C k) cnt)
        + ∑ i ∈ range D.n, D.q i * ex (T i) cnt) ∧
      ∀ (m : ℕ) (f : Eu m → ℝ) (xs : Eu m), SmoothConvex f xs → ∀ s y : Eu m,
        ex L₀ (first (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) D t s y γ₀)
          ≤ ex L fun e => lab f (∇ f) S d₀ t c s (energy f (∇ f) s e.1) (run (∇ f) s e.1) y := by
  obtain ⟨hD, hb, ⟨m, κ, hm, hcert, htr⟩, hr⟩ := hR
  choose Q hQ using hcert
  obtain ⟨P, hP⟩ := leaf_fam (y := fun _ => 1) (l := fun _ => 1 - d₀) hS ht hc
    (Or.inl ⟨one_pos, by simpa using hd⟩)
  set C' : ℕ → WLaw := fun k => if k = 0 then L₀ else C k with hC'
  have e0 : C' 0 = L₀ := by simp [hC']
  have ek : ∀ k, 1 ≤ k → C' k = C k := fun k hk => by
    simp only [hC']; exact ite_eq_right (by omega)
  have hK : Kids D S C' T d t' c' db tb cb :=
    ⟨by rw [e0]; exact h0, fun k k1 k2 => by rw [ek k k1]; exact hC k k1 k2, hT⟩
  have c1 : ∀ k, 1 ≤ k → k < D.n → ex (C' k) (fun _ => 1) = 1 := fun k k1 k2 =>
    (hK.early k k1 k2).total
  have t1 : ∀ i < D.n, ex (T i) (fun _ => 1) = 1 := fun i hi => (hT i hi).total
  have hstr := step_str (T := T) (P := P) hD hb hS.le (fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    exacts [hK.first, (hK.early k h hk).str]) (fun i hi => (hT i hi).str) hP.str
  have R0 : ∑ i ∈ range D.n, D.r i = 0 := sum_eq_zero fun i hi => hr0 i (mem_range.1 hi)
  have drop : ∀ g : ℕ → ℝ, ∑ i ∈ range D.n, D.r i * g i = 0 := fun g =>
    sum_eq_zero fun i hi => by rw [hr0 i (mem_range.1 hi), zero_mul]
  have hq : ∑ i ∈ range D.n, D.q i = 1 := by
    have := hb.one; rwa [sum_add_distrib, R0, add_zero] at this
  refine ⟨step D S C' T ρ P 0 ++ step D S C' T ρ P 1, (hstr 0).append (hstr 1), ?_, ?_, ?_, ?_⟩
  · rw [ex_append, step_prob hD c1 t1, step_prob hD c1 t1, e0, R0]
    have : ∑ i ∈ range D.n, D.q i * ρ i 0 + ∑ i ∈ range D.n, D.q i * ρ i 1 = 1 := by
      rw [← sum_add_distrib, ← hq]
      refine sum_congr rfl fun i hi => ?_
      have := hb.ρ1 i (mem_range.1 hi)
      rw [Fin.sum_univ_two] at this
      rw [← mul_add, this, mul_one]
    linear_combination (ex L₀ fun _ => 1) * this
  · rw [ex_append, ← Fin.sum_univ_two (fun j => ex (step D S C' T ρ P j) fun e => e.1.sum),
      step_add hD hb c1 t1 hP.total (fun e => e.1.sum) id (fun a b h => by
      simp only [List.sum_append, List.sum_cons, id]; ring), e0]
    simp only [id, sum_add_distrib, drop, add_zero]
    congr 2
    have hsz := hb.size
    rw [r0 hD.n0 fun k => D.w k * D.a k, hD.w_root, one_mul] at hsz
    have e1 : ∑ k ∈ Ico 1 D.n, D.w k * (ex (C' k) (fun e => e.1.sum) + S * D.h k)
        = S * ((∑ k ∈ Ico 1 D.n, D.w k * D.a k) + ∑ k ∈ Ico 1 D.n, D.w k * D.h k) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [(hK.early k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2).mean]; ring
    have e2 : ∑ i ∈ range D.n, D.q i * (S * D.H i + ex (T i) fun e => e.1.sum)
        = S * ((∑ i ∈ range D.n, (D.q i * (D.H i + D.b i - D.y i) + D.r i * D.L i))
          + ∑ i ∈ range D.n, D.q i) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hy : D.y i = 1 := by
        rw [hb.y_eq i (mem_range.1 hi)]
        simpa using hb.ρ1 i (mem_range.1 hi)
      rw [(hT i (mem_range.1 hi)).mean, hy, hr0 i (mem_range.1 hi)]; ring
    have e3 : ∑ k ∈ Ico 1 D.n, (D.w k * ex (C' k) (fun e => e.1.sum) + D.w k * (S * D.h k))
        = ∑ k ∈ Ico 1 D.n, D.w k * (ex (C' k) (fun e => e.1.sum) + S * D.h k) :=
      sum_congr rfl fun k _ => by ring
    have e4 : ∑ k ∈ Ico 1 D.n, D.w k * (ex (C' k) (fun e => e.1.sum) + S * D.h k)
        + ∑ i ∈ range D.n, D.q i * (S * D.H i + ex (T i) fun e => e.1.sum)
        = S * (1 - D.a 0) := by
      rw [e1, e2, hq]; linear_combination S * hsz
    exact e4
  · rw [ex_append, ← Fin.sum_univ_two (fun j => ex (step D S C' T ρ P j) cnt),
      step_add hD hb c1 t1 hP.total cnt (fun _ => 0) (fun a b h => by
        simp only [cnt]; push_cast; ring), e0]
    simp only [add_zero, zero_add, sum_add_distrib, drop]
    congr 3
    exact sum_congr rfl fun k hk => by rw [ek k (mem_Ico.1 hk).1]
  · intro n f xs H s y
    have h := step_lab (ρ := ρ) H hS.le hD hb (hQ n) (htr n) hK hP s y
    rw [e0, hm, Fin.sum_univ_two] at h
    rw [ex_append]
    refine h.trans (le_of_eq (congrArg₂ _ ?_ ?_)) <;>
    · refine congrArg _ (funext fun e => ?_)
      simp only [lab, pf, sF, sG, sE, sO, cmp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring

/-- **A paired rule.** The head runs at size `s S` and returns the continuation. -/
theorem paired {D₀ : Geo} {D : Fin 2 → Geo} {ρ₀ : ℕ → Fin 2 → ℝ} {ρ : Fin 2 → ℕ → Fin 2 → ℝ}
    {S s β K d₀ t c g₀ V : ℝ} {y l γ₀ : Fin 2 → ℝ} {d t' c' db tb cb v vb : ℕ → ℝ}
    {d' t'' c'' db' tb' cb' v' vb' : Fin 2 → ℕ → ℝ} (hS : 0 < S) (hs : 0 < s) (hK : 0 < K)
    (hd : 0 ≤ d₀) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hH : Tree D₀ ρ₀ y l 0 0 g₀ d t' c' db tb cb)
    (hR : ∀ j, Tree (D j) (ρ j) (fun _ => 1) (fun _ => 1 - d₀) t c (γ₀ j) (d' j) (t'' j) (c'' j)
      (db' j) (tb' j) (cb' j))
    (hr0 : ∀ j, ∀ i < (D j).n, (D j).r i = 0)
    (hy : ∀ j, (D j).a 0 = s * y j) (hl : ∀ j, γ₀ j = s ^ 2 * l j)
    (hfb : (0 < y 0 ∧ l 0 ≤ y 0 ^ 2) ∨ (0 < y 1 ∧ l 1 ≤ y 1 ^ 2))
    (hγ : g₀ ≤ (1 - d 0) * D₀.a 0 ^ 2) (h00 : t' 0 = 0 ∧ c' 0 = 0)
    (hC : ∀ k < D₀.n, Kid S β K (s * D₀.a k) (d k) (t' k) (c' k) (v k))
    (hT : ∀ i < D₀.n, Kid S β K (s * D₀.b i) (db i) (tb i) (cb i) (vb i))
    (hC' : ∀ j, ∀ k, 1 ≤ k → k < (D j).n →
      Kid S β K ((D j).a k) (d' j k) (t'' j k) (c'' j k) (v' j k))
    (hT' : ∀ j, ∀ i < (D j).n, Kid S β K ((D j).b i) (db' j i) (tb' j i) (cb' j i) (vb' j i))
    (hv : ∀ j, (∀ k < (D j).n, 0 ≤ v' j k) ∧ ∀ i < (D j).n, 0 ≤ vb' j i)
    (hW : (∑ k ∈ range D₀.n, D₀.w k * ((s * D₀.a k) ^ β * v k))
        + (∑ i ∈ range D₀.n, D₀.q i * ((s * D₀.b i) ^ β * vb i))
        + ∑ j, (∑ i ∈ range D₀.n, D₀.q i * ρ₀ i j)
          * ((∑ k ∈ Ico 1 (D j).n, (D j).w k * ((D j).a k ^ β * v' j k))
            + ∑ i ∈ range (D j).n, (D j).q i * ((D j).b i ^ β * vb' j i))
      < V * (1 - ∑ i ∈ range D₀.n, D₀.r i)) :
    ∃ L, Valid S d₀ t c L ∧ ex L cnt ≤ K * S ^ β * V := by
  have hsS : 0 < s * S := mul_pos hs hS
  obtain ⟨hD, hb, ⟨m, κ, hm, hcert, htr⟩, hr⟩ := hH
  choose Q hQ using hcert
  obtain ⟨C, hC⟩ := choose_kids hC
  obtain ⟨T, hT⟩ := choose_kids hT
  have e1 : ∀ a : ℝ, s * a * S = a * (s * S) := fun a => by ring
  have c0 := (hC 0 hD.n0).1
  rw [h00.1, h00.2, e1] at c0
  have hK' : Kids D₀ (s * S) C T d t' c' db tb cb :=
    ⟨c0.str, fun k _ k2 => by have := (hC k k2).1; rwa [e1] at this,
      fun i hi => by have := (hT i hi).1; rwa [e1] at this⟩
  obtain ⟨P, hP⟩ := leaf_fam (y := y) (l := l) (t := 0) (c := 0) hsS le_rfl le_rfl hfb
  have hC'' : ∀ j, ∃ C : ℕ → WLaw, ∀ k < (D j).n, 1 ≤ k →
      Valid ((D j).a k * S) (d' j k) (t'' j k) (c'' j k) (C k)
        ∧ ex (C k) cnt ≤ K * ((D j).a k * S) ^ β * v' j k := fun j => by
    refine choose_kids (P := fun k L => 1 ≤ k → Valid ((D j).a k * S) (d' j k) (t'' j k) (c'' j k) L
      ∧ ex L cnt ≤ K * ((D j).a k * S) ^ β * v' j k) fun k k2 => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact ⟨[], fun h => absurd h (by omega)⟩
    · obtain ⟨L, hL⟩ := hC' j k h k2; exact ⟨L, fun _ => hL⟩
  choose C₁ hC₁ using hC''
  choose T₁ hT₁ using fun j => choose_kids (hT' j)
  set N := K * S ^ β with hN
  have hNp : 0 < N := mul_pos hK (Real.rpow_pos_of_pos hS β)
  set R := ∑ i ∈ range D₀.n, D₀.r i with hRdef
  set A := (∑ k ∈ range D₀.n, D₀.w k * ((s * D₀.a k) ^ β * v k))
        + (∑ i ∈ range D₀.n, D₀.q i * ((s * D₀.b i) ^ β * vb i)) with hAdef
  set B : Fin 2 → ℝ := fun j => (∑ k ∈ Ico 1 (D j).n, (D j).w k * ((D j).a k ^ β * v' j k))
            + ∑ i ∈ range (D j).n, (D j).q i * ((D j).b i ^ β * vb' j i) with hBdef
  set π : Fin 2 → ℝ := fun j => ∑ i ∈ range D₀.n, D₀.q i * ρ₀ i j with hπ
  have hR1 : 0 < 1 - R := sub_pos.2 hr
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    have ok := (hR j).ok
    refine add_nonneg (sum_nonneg fun k hk => ?_) (sum_nonneg fun i hi => ?_)
    · have hk := (mem_Ico.1 hk).2
      exact mul_nonneg (ok.w0 k hk) (mul_nonneg (Real.rpow_nonneg (ok.a0 k hk) _) ((hv j).1 k hk))
    · have hi := mem_range.1 hi
      exact mul_nonneg (ok.q0 i hi) (mul_nonneg (Real.rpow_nonneg (ok.b0 i hi) _) ((hv j).2 i hi))
  have hA : (∑ k ∈ range D₀.n, D₀.w k * ex (C k) cnt) + (∑ i ∈ range D₀.n, D₀.q i * ex (T i) cnt)
      ≤ N * A / (1 - R) * (1 - R) := by
    rw [div_mul_cancel₀ _ hR1.ne', hAdef, mul_add, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun k hk => ?_) (sum_le_sum fun i hi => ?_)
    · have hk := mem_range.1 hk
      have := mul_le_mul_of_nonneg_left ((hC k hk).2) (hD.w0 k hk)
      rw [kid_scale hS.le (mul_nonneg hs.le (hD.a0 k hk))] at this
      exact this.trans (le_of_eq (by rw [hN]; ring))
    · have hi := mem_range.1 hi
      have := mul_le_mul_of_nonneg_left ((hT i hi).2) (hD.q0 i hi)
      rw [kid_scale hS.le (mul_nonneg hs.le (hD.b0 i hi))] at this
      exact this.trans (le_of_eq (by rw [hN]; ring))
  set G := V * (1 - R) - (A + ∑ j, π j * B j) with hG
  have hGp : 0 < G := sub_pos.2 hW
  set U := (1 - R) + N * (B 0 + B 1) with hU
  have hUp : 0 < U := add_pos_of_pos_of_nonneg hR1
    (mul_nonneg hNp.le (add_nonneg (hB0 0) (hB0 1)))
  obtain ⟨P', h1, h2, h3⟩ := retry (ρ := ρ₀) (Q := Q) hsS.le hD hb hQ htr hK' c0.total c0.mean
    (by rw [hm]; exact first_ok hsS.le le_rfl hγ c0) hP hr _ hA (N * G / U)
    (div_pos (mul_pos hNp hGp) hUp)
  choose L l1 l2 l3 l4 l5 using fun j => tail_step (L₀ := P' j) hS hd ht hc (hR j) (hr0 j)
    (fun k k1 k2 => (hC₁ j k k2 k1).1) (fun i hi => (hT₁ j i hi).1) (h1.str j)
  have tot := h1.total; have mean := h1.mean
  simp only [Fin.sum_univ_two] at tot mean
  refine ⟨L 0 ++ L 1, ⟨(l1 0).append (l1 1), ?_, ?_, ?_⟩, ?_⟩
  · rw [ex_append, l2, l2, tot]
  · rw [ex_append, l3, l3, hy, hy]
    linear_combination mean + S * tot
  · intro n f xs H x Y
    rw [ex_append]
    refine le_trans ?_ (add_le_add (l5 0 n f xs H x Y) (l5 1 n f xs H x Y))
    have a1 := h1.lab n f xs H x Y
    have a2 : 0 ≤ ∑ j, ex (P' j) fun e => cmp (sF f S) (s * y j) x (sE f (∇ f) x e)
        (sO (∇ f) x e) Y := by
      have b1 : ∀ j, 2 * f Y * (s * S * y j * ex (P' j) (fun _ => 1) - ex (P' j) fun e => e.1.sum)
          ≤ ex (P' j) fun e => cmp (sF f S) (s * y j) x (sE f (∇ f) x e) (sO (∇ f) x e) Y := by
        intro j
        have := ex_mono (L := P' j) (φ := fun e => 2 * f Y * (s * S * y j - e.1.sum))
          (ψ := fun e => cmp (sF f S) (s * y j) x (sE f (∇ f) x e) (sO (∇ f) x e) Y)
          (h1.str j).nonneg fun a ha => by
            have := upper_nonneg f (∇ f) H.support Y a.2.1 ((h1.str j).steps a ha) x
            simp only [cmp, sF, sE, sO]; linarith
        rwa [ex_mul, ex_sub, ex_const] at this
      refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => b1 j)
      rw [Fin.sum_univ_two]
      linear_combination (2 * f Y) * mean
    simp only [Fin.sum_univ_two] at a1 a2
    have a3 := mul_nonneg ht a2
    rw [mul_add, ← ex_mul, ← ex_mul] at a3
    have a4 := add_nonneg a1 a3
    rw [add_add_add_comm, ← ex_add, ← ex_add] at a4
    refine a4.trans (le_of_eq (congrArg₂ _ ?_ ?_)) <;>
    · refine congrArg _ (funext fun e => ?_)
      simp only [first, pf, hy, hl, sF, sG, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, cmp]
      ring
  · rw [ex_append, l4, l4]
    rw [Fin.sum_univ_two] at h2
    have hBj : ∀ j, (∑ k ∈ Ico 1 (D j).n, (D j).w k * ex (C₁ j k) cnt)
        + (∑ i ∈ range (D j).n, (D j).q i * ex (T₁ j i) cnt) ≤ N * B j := fun j => by
      have ok := (hR j).ok
      rw [hBdef, mul_add, mul_sum, mul_sum]
      refine add_le_add (sum_le_sum fun k hk => ?_) (sum_le_sum fun i hi => ?_)
      · obtain ⟨k1, hk⟩ := mem_Ico.1 hk
        have := mul_le_mul_of_nonneg_left ((hC₁ j k hk k1).2) (ok.w0 k hk)
        rw [kid_scale hS.le (ok.a0 k hk)] at this
        exact this.trans (le_of_eq (by rw [hN]; ring))
      · have hi := mem_range.1 hi
        have := mul_le_mul_of_nonneg_left ((hT₁ j i hi).2) (ok.q0 i hi)
        rw [kid_scale hS.le (ok.b0 i hi)] at this
        exact this.trans (le_of_eq (by rw [hN]; ring))
    set ε := N * G / U with hε
    have hp0 : ∀ j, 0 ≤ ex (P' j) fun _ => 1 := fun j => by
      have := ex_mono (L := P' j) (φ := fun _ => 0) (ψ := fun _ => 1) (h1.str j).nonneg
        fun _ _ => zero_le_one
      rwa [ex_const _ 0, zero_mul] at this
    have g : ∀ j, ex (P' j) (fun _ => 1) * ((∑ k ∈ Ico 1 (D j).n, (D j).w k * ex (C₁ j k) cnt)
        + (∑ i ∈ range (D j).n, (D j).q i * ex (T₁ j i) cnt)) * (1 - R)
        ≤ (π j + ε) * (N * B j) := fun j => by
      have a1 := mul_le_mul_of_nonneg_left (hBj j) (hp0 j)
      have a2 := mul_le_mul_of_nonneg_right a1 hR1.le
      have a3 := mul_le_mul_of_nonneg_right (h3 j) (mul_nonneg hNp.le (hB0 j))
      refine a2.trans (le_trans (le_of_eq (by ring)) a3)
    have g0 := g 0; have g1 := g 1
    have h2' := mul_le_mul_of_nonneg_right h2 hR1.le
    have e5 : (N * A / (1 - R) + ε) * (1 - R) = N * A + ε * (1 - R) := by
      rw [add_mul, div_mul_cancel₀ _ hR1.ne']
    rw [e5] at h2'
    have e6 : ε * U = N * G := div_mul_cancel₀ _ hUp.ne'
    refine le_of_mul_le_mul_right ?_ hR1
    have e7 : N * V * (1 - R) = N * (A + (π 0 * B 0 + π 1 * B 1)) + ε * U := by
      rw [e6, hG, Fin.sum_univ_two]; ring
    rw [e7, hU]
    linarith

/-! ### Induction on the size -/

/-- **Recursion.** `P S` at small sizes and a step that uses `P` only at sizes in `[1, σ S]`. -/
theorem size_induction {P : ℝ → Prop} {M σ : ℝ} (hM : 0 < M) (hσ0 : 0 < σ) (hσ : σ < 1)
    (h0 : ∀ S, 1 ≤ S → S ≤ M → P S)
    (h1 : ∀ S, M ≤ S → (∀ S', 1 ≤ S' → S' ≤ σ * S → P S') → P S) : ∀ S, 1 ≤ S → P S := by
  have key : ∀ n : ℕ, ∀ S, 1 ≤ S → σ ^ n * S ≤ M → P S := by
    intro n
    induction n with
    | zero => intro S h h'; exact h0 S h (by simpa using h')
    | succ n ih =>
      intro S h h'
      rcases le_total S M with hS | hS
      · exact h0 S h hS
      · refine h1 S hS fun S' a b => ih S' a ?_
        refine le_trans (mul_le_mul_of_nonneg_left b (by positivity)) ?_
        rw [← mul_assoc, ← pow_succ]; exact h'
  intro S hS
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hM (by linarith : 0 < S)) hσ
  exact key n S hS ((lt_div_iff₀ (by linarith)).1 hn).le

/-! ### Endgame -/

def Valid.toLaw {S d t c : ℝ} {L : WLaw} (h : Valid S d t c L) : Law where
  n := L.length
  p := fun i => L[i].1
  h := fun i => L[i].2.1
  p_nonneg := fun i => h.str.nonneg _ (List.getElem_mem _)
  p_sum := by
    have := h.total
    rw [ex_eq_sum] at this
    simpa using this
  h_nonneg := fun i => h.str.steps _ (List.getElem_mem _)

theorem Valid.gapLaw {S d t c K β : ℝ} {L : WLaw} (h : Valid S d t c L) (hd : d ≤ 1) (h0 : t = 0)
    (h0' : c = 0) (hN : ex L cnt ≤ K * S ^ β - 10) : GapLaw K β S := by
  refine ⟨h.toLaw, fun i => L[i].2.2, fun n f xs H x => ?_,
    fun i => h.str.len _ (List.getElem_mem _), by rw [ex_eq_sum] at hN; exact hN⟩
  have a1 := h.lab n f xs H x xs
  have a2 := h.str.cmp_nonneg (S := S) (by rw [h.mean, h.total, mul_one]) H x xs
  have a3 := add_nonneg a1 a2
  rw [← ex_add] at a3
  have a4 := a3.trans (ex_le h.str.nonneg fun e => show _ ≤
    ‖x - xs‖ ^ 2 + (- (2 * S)) * (f (run (∇ f) x e.1) - f xs) by
      have b1 : 0 ≤ (1 - d) * S ^ 2 * ‖∇ f (run (∇ f) x e.1)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      have b2 := sq_nonneg ‖run (∇ f) x e.1 - xs‖
      simp only [Rec.lab, Rec.cmp, h0, h0', zero_mul, add_zero]
      linarith)
  rw [ex_add, ex_const, h.total, ex_mul, ex_eq_sum] at a4
  have : ∑ i, h.toLaw.p i * (f (run (∇ f) x (h.toLaw.h i)) - f xs)
      = ∑ i : Fin L.length, L[i].1 * (f (run (∇ f) x L[i].2.1) - f xs) := rfl
  rw [this]
  linarith

end Rec
