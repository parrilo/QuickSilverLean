import LeanCertificates.Rate

/-!
# The recursive construction and its expected number of leaves

A draw is a schedule together with its number of base leaves. Laws are weighted lists of draws.
A rule at a state `s` chooses a word `c₀, h₁, c₁, h₂, c₂, …` alternating recursive calls and
single steps. Calls that occur in several words share one law, but their draws are sampled
afresh, which has the same distribution as sharing a prefix.
-/

namespace Rec

abbrev Draw := List ℝ × ℕ
abbrev WLaw := List (ℝ × Draw)

/-- Expectation (total weight is not assumed to be one). -/
def ex (L : WLaw) (φ : Draw → ℝ) : ℝ := (L.map fun a => a.1 * φ a.2).sum

@[simp] theorem ex_nil (φ) : ex [] φ = 0 := rfl
@[simp] theorem ex_cons (a L φ) : ex (a :: L) φ = a.1 * φ a.2 + ex L φ := by simp [ex]
@[simp] theorem ex_append (L M φ) : ex (L ++ M) φ = ex L φ + ex M φ := by simp [ex]

theorem ex_add (L φ ψ) : ex L (fun a => φ a + ψ a) = ex L φ + ex L ψ := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; ring

theorem ex_const (L) (c : ℝ) : ex L (fun _ => c) = c * ex L (fun _ => 1) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; ring

/-- A probability law on draws of total step length `S` with `2N-1` steps for `N` leaves. -/
structure IsLaw (S : ℝ) (L : WLaw) : Prop where
  nonneg : ∀ a ∈ L, 0 ≤ a.1
  steps : ∀ a ∈ L, ∀ t ∈ a.2.1, 0 ≤ t
  mass : ∀ a ∈ L, a.2.1.sum = S
  len : ∀ a ∈ L, a.2.1.length + 1 = 2 * a.2.2
  total : ex L (fun _ => 1) = 1

/-- Independent draws joined by one step `h`. -/
def glue (h : ℝ) (L M : WLaw) : WLaw :=
  L.flatMap fun a => M.map fun b => (a.1 * b.1, (a.2.1 ++ h :: b.2.1, a.2.2 + b.2.2))

theorem ex_glue (h L M φ) : ex (glue h L M) φ
    = ex L fun a => ex M fun b => φ (a.1 ++ h :: b.1, a.2 + b.2) := by
  induction L with
  | nil => simp [glue]
  | cons a L ih =>
    have h1 : ∀ M : WLaw, ex (M.map fun b => (a.1 * b.1, (a.2.1 ++ h :: b.2.1, a.2.2 + b.2.2))) φ
        = a.1 * ex M fun b => φ (a.2.1 ++ h :: b.1, a.2.2 + b.2) := by
      intro M
      induction M with
      | nil => simp
      | cons b M ihM => simp [ihM]; ring
    simp only [glue, List.flatMap_cons, ex_append, h1, ex_cons] at ih ⊢
    rw [ih]

theorem IsLaw.glue {A B h : ℝ} {L M : WLaw} (hL : IsLaw A L) (hM : IsLaw B M) (hh : 0 ≤ h) :
    IsLaw (A + h + B) (glue h L M) := by
  have key : ∀ c ∈ Rec.glue h L M, ∃ a ∈ L, ∃ b ∈ M,
      c = (a.1 * b.1, (a.2.1 ++ h :: b.2.1, a.2.2 + b.2.2)) := by
    intro c hc
    simp only [Rec.glue, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨a, ha, b, hb, rfl⟩ := hc
    exact ⟨a, ha, b, hb, rfl⟩
  constructor
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := key c hc
    exact mul_nonneg (hL.nonneg a ha) (hM.nonneg b hb)
  · intro c hc t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := key c hc
    simp only [List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact hL.steps a ha t ht
    · exact hh
    · exact hM.steps b hb t ht
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := key c hc
    simp only [List.sum_append, List.sum_cons, hL.mass a ha, hM.mass b hb]
    ring
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := key c hc
    have h1 := hL.len a ha
    have h2 := hM.len b hb
    simp only [List.length_append, List.length_cons]
    omega
  · rw [ex_glue]
    simp only [hM.total, hL.total]

theorem leaves_glue {A B h : ℝ} {L M : WLaw} (hL : IsLaw A L) (hM : IsLaw B M) :
    ex (glue h L M) (fun a => (a.2 : ℝ))
      = ex L (fun a => (a.2 : ℝ)) + ex M (fun a => (a.2 : ℝ)) := by
  rw [ex_glue]
  have : (fun a : Draw => ex M fun b : Draw => (((a.2 + b.2 : ℕ)) : ℝ))
      = fun a : Draw => (a.2 : ℝ) + ex M (fun b => (b.2 : ℝ)) := by
    funext a
    push_cast
    rw [ex_add, ex_const, hM.total, mul_one]
  rw [this, ex_add, ex_const L, hL.total, mul_one]

/-- A word: the first call, then steps each followed by a call. Calls are indices. -/
abbrev Word := ℕ × List (ℝ × ℕ)

def Word.calls (w : Word) : List ℕ := w.1 :: w.2.map Prod.snd

/-- The law of a word on a block of mass `S`, given the laws of the calls. -/
def wordLaw (S : ℝ) (C : ℕ → WLaw) : ℕ → List (ℝ × ℕ) → WLaw
  | c, [] => C c
  | c, (h, c') :: w => glue (S * h) (C c) (wordLaw S C c' w)

/-- One rule: probabilities and words, a relative mass and a state for each call. -/
structure Rule (σ : Type*) where
  out : List (ℝ × Word)
  a : ℕ → ℝ
  child : ℕ → σ

def Rule.IsCall {σ} (r : Rule σ) (k : ℕ) : Prop := ∃ o ∈ r.out, k ∈ o.2.calls

/-- The law of a block of mass `S` under a rule. -/
def Rule.law {σ} (r : Rule σ) (S : ℝ) (C : ℕ → WLaw) : WLaw :=
  r.out.flatMap fun o => (wordLaw S C o.2.1 o.2.2).map fun a => (o.1 * a.1, a.2)

/-- The splitting data of a rule is a probability law on words of relative mass one. -/
structure Rule.Ok {σ} (r : Rule σ) (ρ : ℝ) : Prop where
  prob_nonneg : ∀ o ∈ r.out, 0 ≤ o.1
  prob_sum : (r.out.map Prod.fst).sum = 1
  step_nonneg : ∀ o ∈ r.out, ∀ x ∈ o.2.2, 0 ≤ x.1
  a_pos : ∀ k, r.IsCall k → 0 < r.a k
  a_le : ∀ k, r.IsCall k → r.a k ≤ ρ
  mass : ∀ o ∈ r.out, r.a o.2.1 + (o.2.2.map fun x => x.1 + r.a x.2).sum = 1

theorem wordLaw_isLaw {S : ℝ} (hS : 0 ≤ S) (C : ℕ → WLaw) (a : ℕ → ℝ) (c : ℕ)
    (w : List (ℝ × ℕ)) (hC : ∀ k ∈ Word.calls (c, w), IsLaw (a k * S) (C k))
    (hw : ∀ x ∈ w, 0 ≤ x.1) :
    IsLaw ((a c + (w.map fun x => x.1 + a x.2).sum) * S) (wordLaw S C c w) ∧
    ex (wordLaw S C c w) (fun d => (d.2 : ℝ))
      = ((Word.calls (c, w)).map fun k => ex (C k) fun d => (d.2 : ℝ)).sum := by
  induction w generalizing c with
  | nil => simpa [wordLaw, Word.calls] using hC c (by simp [Word.calls])
  | cons x w ih =>
    obtain ⟨h, c'⟩ := x
    have h1 := hC c (by simp [Word.calls])
    obtain ⟨h2, h3⟩ := ih c' (fun k hk => hC k (by
      simp only [Word.calls, List.map_cons, List.mem_cons] at hk ⊢; exact Or.inr hk))
      (fun y hy => hw y (by simp [hy]))
    constructor
    · have := h1.glue h2 (mul_nonneg hS (hw (h, c') (by simp)))
      simp only [wordLaw, List.map_cons, List.sum_cons]
      convert this using 1
      ring
    · simp only [wordLaw]
      rw [leaves_glue h1 h2, h3]
      simp [Word.calls]

theorem ex_scale (q : ℝ) (L φ) : ex (L.map fun a => (q * a.1, a.2)) φ = q * ex L φ := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; ring

theorem ex_law {σ} (r : Rule σ) (S C φ) : ex (r.law S C) φ
    = (r.out.map fun o => o.1 * ex (wordLaw S C o.2.1 o.2.2) φ).sum := by
  unfold Rule.law
  induction r.out with
  | nil => simp
  | cons o l ih => simp only [List.flatMap_cons, ex_append, ex_scale, ih, List.map_cons,
      List.sum_cons]

theorem Rule.Ok.isLaw {σ} {r : Rule σ} {ρ S : ℝ} (h : r.Ok ρ) (hS : 0 ≤ S) (C : ℕ → WLaw)
    (hC : ∀ k, r.IsCall k → IsLaw (r.a k * S) (C k)) : IsLaw S (r.law S C) := by
  have hw : ∀ o ∈ r.out, IsLaw S (wordLaw S C o.2.1 o.2.2) := by
    intro o ho
    have := (wordLaw_isLaw hS C r.a o.2.1 o.2.2 (fun k hk => hC k ⟨o, ho, hk⟩)
      (h.step_nonneg o ho)).1
    rwa [h.mass o ho, one_mul] at this
  have key : ∀ d ∈ r.law S C, ∃ o ∈ r.out, ∃ a ∈ wordLaw S C o.2.1 o.2.2, d = (o.1 * a.1, a.2) := by
    intro d hd
    simp only [Rule.law, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨o, ho, a, ha, rfl⟩ := hd
    exact ⟨o, ho, a, ha, rfl⟩
  constructor
  · intro d hd
    obtain ⟨o, ho, a, ha, rfl⟩ := key d hd
    exact mul_nonneg (h.prob_nonneg o ho) ((hw o ho).nonneg a ha)
  · intro d hd
    obtain ⟨o, ho, a, ha, rfl⟩ := key d hd
    exact (hw o ho).steps a ha
  · intro d hd
    obtain ⟨o, ho, a, ha, rfl⟩ := key d hd
    exact (hw o ho).mass a ha
  · intro d hd
    obtain ⟨o, ho, a, ha, rfl⟩ := key d hd
    exact (hw o ho).len a ha
  · rw [ex_law]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun o ho => ?_)) h.prob_sum
    rw [(hw o ho).total, mul_one]

/-! ### The leaf count -/

/-- Expected leaves `e`, budget `y`, power `x` of a call. Small calls obey `e ≤ 1 + y - t x`,
large ones `e ≤ y - D`. If the powers of the others pay for the constants then the word
inherits the shift `-D`. -/
theorem word_count {ι : Type*} (l : List ι) (e y x : ι → ℝ) (t t₀ D : ℝ) (ht : t₀ ≤ t)
    (hx : ∀ i ∈ l, 0 ≤ x i) (hD : (l.length : ℝ) ≤ D)
    (he : ∀ i ∈ l, e i ≤ 1 + y i - t * x i ∨ e i ≤ y i - D)
    (h0 : (l.length : ℝ) + D ≤ t₀ * (l.map x).sum)
    (h1 : ∀ i ∈ l, (l.length : ℝ) - 1 ≤ t₀ * ((l.map x).sum - x i)) (ht0 : 0 ≤ t₀) :
    (l.map e).sum ≤ (l.map y).sum - D := by
  have hD0 : 0 ≤ D := le_trans (Nat.cast_nonneg _) hD
  have htt : 0 ≤ t := ht0.trans ht
  have key : ∀ l' : List ι, (∀ i ∈ l', i ∈ l) →
      ((l'.map e).sum ≤ (l'.map y).sum + l'.length - t * (l'.map x).sum) ∨
      (∃ i ∈ l', (l'.map e).sum ≤ (l'.map y).sum - D + (l'.length - 1)
        - t * ((l'.map x).sum - x i)) ∨
      ((l'.map e).sum ≤ (l'.map y).sum - 2 * D + l'.length) := by
    intro l'
    induction l' with
    | nil => intro _; left; simp
    | cons a l' ih =>
      intro hl
      have hl' : ∀ i ∈ l', i ∈ l := fun i hi => hl i (by simp [hi])
      have hxa := mul_nonneg htt (hx a (hl a (by simp)))
      have hxs : 0 ≤ t * (l'.map x).sum := mul_nonneg htt
        (List.sum_nonneg (by simpa using fun i hi => hx i (hl' i hi)))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases he a (hl a (by simp)) with ha | ha <;> rcases ih hl' with h | ⟨i, hi, h⟩ | h
      · left; linarith
      · right; left; exact ⟨i, by simp [hi], by linarith⟩
      · right; right; linarith
      · right; left; exact ⟨a, by simp, by linarith⟩
      · right; right
        have : 0 ≤ t * ((l'.map x).sum - x i) := by
          refine mul_nonneg htt (sub_nonneg.2 ?_)
          exact List.single_le_sum (by simpa using fun j hj => hx j (hl' j hj)) _
            (List.mem_map_of_mem hi)
        linarith
      · right; right; linarith
  have hsum : ∀ i ∈ l, 0 ≤ (l.map x).sum - x i := fun i hi => sub_nonneg.2
    (List.single_le_sum (by simpa using hx) _ (List.mem_map_of_mem hi))
  have hsum0 : 0 ≤ (l.map x).sum := List.sum_nonneg (by simpa using hx)
  rcases key l (fun _ h => h) with h | ⟨i, hi, h⟩ | h
  · have := mul_le_mul_of_nonneg_right ht hsum0
    linarith
  · have h2 := h1 i hi
    have := mul_le_mul_of_nonneg_right ht (hsum i hi)
    linarith
  · linarith

/-- All data of the recursion. `V s S L` is the inequality that the state `s` asks of a law of
mass `S`, `price` is the unit work price. -/
structure System (σ : Type*) (V : σ → ℝ → WLaw → Prop) (β K κ A D Q ρ : ℝ) where
  rule : σ → Rule σ
  price : σ → ℝ
  ok : ∀ s, (rule s).Ok ρ
  /-- soundness of the join: valid children give a valid parent -/
  join : ∀ s S, 0 < S → ∀ C : ℕ → WLaw,
    (∀ k, (rule s).IsCall k → IsLaw ((rule s).a k * S) (C k) ∧
      V ((rule s).child k) ((rule s).a k * S) (C k)) → V s S ((rule s).law S C)
  /-- small blocks -/
  small : ∀ s S, 0 < S → S ≤ Q → ∃ L, IsLaw S L ∧ V s S L ∧
    ex L (fun d => (d.2 : ℝ)) ≤ 1 + A * S ^ β
  /-- the work inequality -/
  work : ∀ s, ((rule s).out.map fun o => o.1 *
    ((o.2.calls.map fun k => (rule s).a k ^ β * price ((rule s).child k)).sum)).sum ≤ price s
  price_floor : ∀ s, κ ≤ K * price s
  words_len : ∀ s, ∀ o ∈ (rule s).out, (o.2.calls.length : ℝ) ≤ D
  words_none : ∀ s, ∀ o ∈ (rule s).out, (o.2.calls.length : ℝ) + D
    ≤ (κ - A) * Q ^ β * (o.2.calls.map fun k => (rule s).a k ^ β).sum
  words_one : ∀ s, ∀ o ∈ (rule s).out, ∀ k ∈ o.2.calls, (o.2.calls.length : ℝ) - 1
    ≤ (κ - A) * Q ^ β * ((o.2.calls.map fun k => (rule s).a k ^ β).sum - (rule s).a k ^ β)

/-- The recursion produces, at every state and mass, a valid law whose expected number of leaves
is at most `K S^β price(s) - D` above the base threshold. -/
theorem System.exists_law {σ V} {β K κ A D Q ρ : ℝ} (Y : System σ V β K κ A D Q ρ)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hκ : A ≤ κ) (hQ : 0 < Q) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (s : σ) (S : ℝ) (hS : 0 < S) :
    ∃ L, IsLaw S L ∧ V s S L ∧
      ((S ≤ Q ∧ ex L (fun d => (d.2 : ℝ)) ≤ 1 + A * S ^ β) ∨
       (Q < S ∧ ex L (fun d => (d.2 : ℝ)) ≤ K * S ^ β * Y.price s - D)) := by
  -- induct on the number of contractions needed to reach the threshold
  obtain ⟨n, hn⟩ : ∃ n : ℕ, S * ρ ^ n ≤ Q := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hQ hS) hρ
    exact ⟨n, by rw [lt_div_iff₀ hS] at hn; linarith⟩
  induction n generalizing s S with
  | zero =>
    obtain ⟨L, h1, h2, h3⟩ := Y.small s S hS (by simpa using hn)
    exact ⟨L, h1, h2, Or.inl ⟨by simpa using hn, h3⟩⟩
  | succ n ih =>
    by_cases hSQ : S ≤ Q
    · obtain ⟨L, h1, h2, h3⟩ := Y.small s S hS hSQ
      exact ⟨L, h1, h2, Or.inl ⟨hSQ, h3⟩⟩
    push Not at hSQ
    set r := Y.rule s with hr
    have hok : r.Ok ρ := Y.ok s
    have hchild : ∀ k, ∃ L, r.IsCall k → IsLaw (r.a k * S) L ∧ V (r.child k) (r.a k * S) L ∧
        ((r.a k * S ≤ Q ∧ ex L (fun d => (d.2 : ℝ)) ≤ 1 + A * (r.a k * S) ^ β) ∨
        (Q < r.a k * S ∧
          ex L (fun d => (d.2 : ℝ)) ≤ K * (r.a k * S) ^ β * Y.price (r.child k) - D)) := by
      intro k
      by_cases hk : r.IsCall k
      · have hle : r.a k * S * ρ ^ n ≤ Q := by
          refine le_trans ?_ hn
          have := mul_le_mul_of_nonneg_right (hok.a_le k hk) (by positivity : 0 ≤ S * ρ ^ n)
          calc r.a k * S * ρ ^ n = r.a k * (S * ρ ^ n) := by ring
            _ ≤ ρ * (S * ρ ^ n) := this
            _ = S * ρ ^ (n + 1) := by ring
        obtain ⟨L, h⟩ := ih (r.child k) (r.a k * S) (mul_pos (hok.a_pos k hk) hS) hle
        exact ⟨L, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hk⟩
    choose C hC using hchild
    have hlaw := hok.isLaw hS.le C (fun k hk => (hC k hk).1)
    refine ⟨r.law S C, hlaw, Y.join s S hS C (fun k hk => ⟨(hC k hk).1, (hC k hk).2.1⟩),
      Or.inr ⟨hSQ, ?_⟩⟩
    have hSβ : 0 ≤ S ^ β := Real.rpow_nonneg hS.le β
    have hQβ : 0 ≤ Q ^ β := Real.rpow_nonneg hQ.le β
    -- each word
    have hword : ∀ o ∈ r.out, ex (wordLaw S C o.2.1 o.2.2) (fun d => (d.2 : ℝ))
        ≤ K * S ^ β * (o.2.calls.map fun k => r.a k ^ β * Y.price (r.child k)).sum - D := by
      intro o ho
      rw [(wordLaw_isLaw hS.le C r.a o.2.1 o.2.2 (fun k hk => (hC k ⟨o, ho, hk⟩).1)
        (hok.step_nonneg o ho)).2]
      have hpow : ∀ k ∈ o.2.calls, (r.a k * S) ^ β = r.a k ^ β * S ^ β := fun k hk =>
        Real.mul_rpow (hok.a_pos k ⟨o, ho, hk⟩).le hS.le
      have hx : ∀ k ∈ o.2.calls, 0 ≤ r.a k ^ β := fun k hk =>
        Real.rpow_nonneg (hok.a_pos k ⟨o, ho, hk⟩).le β
      have := word_count o.2.calls (fun k => ex (C k) fun d => (d.2 : ℝ))
        (fun k => K * S ^ β * (r.a k ^ β * Y.price (r.child k))) (fun k => r.a k ^ β)
        ((κ - A) * S ^ β) ((κ - A) * Q ^ β) D
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQ.le hSQ.le hβ) (by linarith))
        hx (Y.words_len s o ho) ?_ (Y.words_none s o ho) (Y.words_one s o ho)
        (mul_nonneg (by linarith) hQβ)
      · rwa [List.sum_map_mul_left] at this
      · intro k hk
        rcases (hC k ⟨o, ho, hk⟩).2.2 with ⟨_, h⟩ | ⟨_, h⟩
        · left
          rw [hpow k hk] at h
          have h5 := mul_le_mul_of_nonneg_left (Y.price_floor (r.child k))
            (mul_nonneg (hx k hk) hSβ)
          nlinarith
        · right
          rw [hpow k hk] at h
          linarith
    rw [ex_law]
    calc _ ≤ (r.out.map fun o => o.1 * (K * S ^ β *
          (o.2.calls.map fun k => r.a k ^ β * Y.price (r.child k)).sum - D)).sum :=
          List.sum_le_sum fun o ho =>
            mul_le_mul_of_nonneg_left (hword o ho) (hok.prob_nonneg o ho)
      _ = K * S ^ β * (r.out.map fun o => o.1 *
          (o.2.calls.map fun k => r.a k ^ β * Y.price (r.child k)).sum).sum
          - D * (r.out.map Prod.fst).sum := by
          generalize r.out = l
          induction l with
          | nil => simp
          | cons o l ihl => simp only [List.map_cons, List.sum_cons, ihl]; ring
      _ ≤ _ := by
          rw [hok.prob_sum, mul_one]
          have := mul_le_mul_of_nonneg_left (Y.work s) (mul_nonneg hK hSβ)
          linarith

end Rec
