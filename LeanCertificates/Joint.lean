import LeanCertificates.Recursion

/-!
# Independent draws at all nodes of a tree

`avg C k Φ` averages `Φ` over the draw at node `k`, `joint C ks Φ` over all nodes in `ks`.
A word of the tree sees only the draws on its path, so its law is a marginal of the joint law.
-/

namespace Rec

abbrev Draws := ℕ → Draw

theorem ex_congr {L : WLaw} {φ ψ : Draw → ℝ} (h : ∀ a ∈ L, φ a.2 = ψ a.2) : ex L φ = ex L ψ := by
  unfold ex
  rw [List.map_congr_left fun a ha => by rw [h a ha]]

theorem ex_mono {L : WLaw} {φ ψ : Draw → ℝ} (h0 : ∀ a ∈ L, 0 ≤ a.1)
    (h : ∀ a ∈ L, φ a.2 ≤ ψ a.2) : ex L φ ≤ ex L ψ :=
  List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (h0 a ha)

theorem ex_mul (L : WLaw) (c : ℝ) (φ : Draw → ℝ) : ex L (fun a => c * φ a) = c * ex L φ := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; ring

theorem ex_comm (L M : WLaw) (φ : Draw → Draw → ℝ) :
    ex L (fun a => ex M fun b => φ a b) = ex M fun b => ex L fun a => φ a b := by
  induction L with
  | nil => simp [ex_const M 0]
  | cons a L ih => simp only [ex_cons, ih, ex_add, ex_mul]

def avg (C : ℕ → WLaw) (k : ℕ) (Φ : Draws → ℝ) : Draws → ℝ := fun ω =>
  ex (C k) fun d => Φ (Function.update ω k d)

def joint (C : ℕ → WLaw) (ks : List ℕ) (Φ : Draws → ℝ) : Draws → ℝ := ks.foldr (avg C) Φ

variable {C : ℕ → WLaw}

theorem avg_comm {j k : ℕ} (h : j ≠ k) (Φ) : avg C j (avg C k Φ) = avg C k (avg C j Φ) := by
  funext ω
  simp only [avg]
  rw [ex_comm]
  refine ex_congr fun a _ => ex_congr fun b _ => ?_
  rw [Function.update_comm h]

theorem joint_avg {k : ℕ} {ks : List ℕ} (h : k ∉ ks) (Φ) :
    joint C ks (avg C k Φ) = avg C k (joint C ks Φ) := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [joint, List.foldr_cons] at ih ⊢
    rw [ih h.2, avg_comm (Ne.symm h.1)]

theorem joint_perm {ks js : List ℕ} (h : ks.Perm js) (hn : ks.Nodup) (Φ) :
    joint C ks Φ = joint C js Φ := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    rw [ih (List.nodup_cons.1 hn).2]
  | swap a b l =>
    simp only [joint, List.foldr_cons]
    refine avg_comm ?_ _
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact hn.1.1
  | trans h1 _ ih1 ih2 => rw [ih1 hn, ih2 (h1.nodup_iff.1 hn)]

/-- `ω` is a possible joint draw on the nodes in `ks`. -/
def Possible (C : ℕ → WLaw) (ks : List ℕ) (ω : Draws) : Prop :=
  ∀ k ∈ ks, ∃ a ∈ C k, a.2 = ω k

theorem Possible.update {ks : List ℕ} {ω : Draws} (h : Possible C ks ω) (k : ℕ) {a : ℝ × Draw}
    (ha : a ∈ C k) : Possible C ks (Function.update ω k a.2) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; exact ⟨a, ha, by simp⟩
  · simpa [Function.update_of_ne hjk] using h j hj

/-- Averaging preserves inequalities valid on possible draws. -/
theorem joint_mono {all : List ℕ} (h0 : ∀ k ∈ all, ∀ a ∈ C k, 0 ≤ a.1) (ks : List ℕ)
    (hk : ∀ k ∈ ks, k ∈ all) {Φ Ψ : Draws → ℝ} (h : ∀ ω, Possible C all ω → Φ ω ≤ Ψ ω)
    (ω : Draws) (hω : Possible C all ω) : joint C ks Φ ω ≤ joint C ks Ψ ω := by
  induction ks generalizing ω with
  | nil => exact h ω hω
  | cons k ks ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    exact ex_mono (h0 k (hk k (by simp))) fun a ha =>
      ih (fun j hj => hk j (by simp [hj])) _ (hω.update k ha)

theorem joint_zero (ks : List ℕ) : joint C ks (fun _ => 0) = fun _ => 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    rw [ih]
    funext ω
    simp only [avg]
    rw [ex_const, zero_mul]

theorem joint_add (ks : List ℕ) (Φ Ψ : Draws → ℝ) :
    joint C ks (fun ω => Φ ω + Ψ ω) = fun ω => joint C ks Φ ω + joint C ks Ψ ω := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    rw [ih]
    funext ω
    simp only [avg, ex_add]

theorem joint_mul (ks : List ℕ) (c : ℝ) (Φ : Draws → ℝ) :
    joint C ks (fun ω => c * Φ ω) = fun ω => c * joint C ks Φ ω := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    rw [ih]
    funext ω
    simp only [avg, ex_mul]

theorem joint_sum {ι : Type*} (ks : List ℕ) (l : List ι) (Φ : ι → Draws → ℝ) :
    joint C ks (fun ω => (l.map fun i => Φ i ω).sum) = fun ω => (l.map fun i => joint C ks (Φ i) ω).sum := by
  induction l with
  | nil => simp [joint_zero]
  | cons i l ih => simp only [List.map_cons, List.sum_cons, joint_add, ih]

/-- If averaging over node `k` alone gives a nonnegative value, so does the joint average. -/
theorem joint_nonneg {all : List ℕ} (h0 : ∀ k ∈ all, ∀ a ∈ C k, 0 ≤ a.1) {k : ℕ} (hk : k ∈ all)
    (hn : all.Nodup) {Φ : Draws → ℝ} (h : ∀ ω, Possible C all ω → 0 ≤ avg C k Φ ω)
    (ω : Draws) (hω : Possible C all ω) : 0 ≤ joint C all Φ ω := by
  have hp := List.perm_cons_erase hk
  have hn' : k ∉ all.erase k := by rw [hn.mem_erase_iff]; simp
  rw [joint_perm hp hn, show joint C (k :: all.erase k) Φ = avg C k (joint C (all.erase k) Φ)
    from rfl, ← joint_avg hn']
  have := joint_mono h0 (all.erase k) (fun j hj => List.mem_of_mem_erase hj)
    (Φ := fun _ => 0) (Ψ := avg C k Φ) h ω hω
  rwa [joint_zero] at this

/-- Nodes on which `Φ` does not depend can be dropped. -/
theorem joint_drop {ks : List ℕ} (h1 : ∀ k ∈ ks, ex (C k) (fun _ => 1) = 1) {Φ : Draws → ℝ}
    (h : ∀ k ∈ ks, ∀ ω d, Φ (Function.update ω k d) = Φ ω) : joint C ks Φ = Φ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    rw [ih (fun j hj => h1 j (by simp [hj])) fun j hj => h j (by simp [hj])]
    funext ω
    simp only [avg, h k (by simp) ω]
    rw [ex_const, h1 k (by simp), mul_one]

theorem joint_marginal {all ks : List ℕ} (hn : all.Nodup) (hk : ks.Nodup) (hs : ks ⊆ all)
    (h1 : ∀ k ∈ all, ex (C k) (fun _ => 1) = 1) {Φ : Draws → ℝ}
    (h : ∀ k ∈ all, k ∉ ks → ∀ ω d, Φ (Function.update ω k d) = Φ ω) :
    joint C all Φ = joint C ks Φ := by
  have hp : all.Perm (ks ++ all.filter (· ∉ ks)) := by
    refine (List.perm_ext_iff_of_nodup hn ?_).2 fun k => ?_
    · refine hk.append (hn.filter _) fun k h1 h2 => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at h2
      exact h2.2 h1
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hk'; by_cases h2 : k ∈ ks
        · exact Or.inl h2
        · exact Or.inr ⟨hk', h2⟩
      · rintro (h2 | h2)
        · exact hs h2
        · exact h2.1
  rw [joint_perm hp hn]
  have : joint C (ks ++ all.filter (· ∉ ks)) Φ
      = joint C ks (joint C (all.filter (· ∉ ks)) Φ) := by simp [joint, List.foldr_append]
  rw [this, joint_drop (fun k hk' => h1 k (List.mem_of_mem_filter hk')) fun k hk' => ?_]
  simp only [List.mem_filter, decide_eq_true_eq] at hk'
  exact h k hk'.1 hk'.2

/-- The schedule and leaf count that a word makes of the joint draws. -/
def wordDraw (S : ℝ) (ω : Draws) : ℕ → List (ℝ × ℕ) → Draw
  | c, [] => ω c
  | c, (h, c') :: w =>
    let r := wordDraw S ω c' w
    ((ω c).1 ++ S * h :: r.1, (ω c).2 + r.2)

theorem wordDraw_update (S : ℝ) (ω : Draws) (k : ℕ) (d : Draw) (c : ℕ) (w : List (ℝ × ℕ))
    (h : k ∉ Word.calls (c, w)) :
    wordDraw S (Function.update ω k d) c w = wordDraw S ω c w := by
  induction w generalizing c with
  | nil =>
    simp only [Word.calls, List.map_nil, List.mem_singleton] at h
    simp [wordDraw, Function.update_of_ne (Ne.symm h)]
  | cons x w ih =>
    simp only [Word.calls, List.map_cons, List.mem_cons, not_or] at h
    have := ih x.2 (by simpa [Word.calls] using h.2)
    simp only [wordDraw, this, Function.update_of_ne (Ne.symm h.1)]

theorem ex_wordLaw (S : ℝ) (Φ : Draw → ℝ) (c : ℕ) (w : List (ℝ × ℕ))
    (hn : (Word.calls (c, w)).Nodup) (ω : Draws) :
    ex (wordLaw S C c w) Φ = joint C (Word.calls (c, w)) (fun ω => Φ (wordDraw S ω c w)) ω := by
  induction w generalizing c Φ ω with
  | nil => simp [wordLaw, Word.calls, joint, avg, wordDraw]
  | cons x w ih =>
    obtain ⟨h, c'⟩ := x
    have hn' : c ∉ Word.calls (c', w) ∧ (Word.calls (c', w)).Nodup := by
      simpa [Word.calls] using hn
    have e : Word.calls (c, (h, c') :: w) = c :: Word.calls (c', w) := by simp [Word.calls]
    simp only [wordLaw, ex_glue, e]
    show _ = avg C c (joint C (Word.calls (c', w)) _) ω
    rw [← joint_avg hn'.1]
    -- average over the first call innermost, then swap
    have step : ∀ a : Draw, ex (wordLaw S C c' w) (fun b => Φ (a.1 ++ S * h :: b.1, a.2 + b.2))
        = joint C (Word.calls (c', w))
          (fun ω => Φ (a.1 ++ S * h :: (wordDraw S ω c' w).1, a.2 + (wordDraw S ω c' w).2)) ω :=
      fun a => ih (fun b => Φ (a.1 ++ S * h :: b.1, a.2 + b.2)) c' hn'.2 ω
    have e2 : (avg C c fun ω => Φ (wordDraw S ω c ((h, c') :: w)))
        = fun ω => ((C c).map fun a => a.1 * Φ (a.2.1 ++ S * h :: (wordDraw S ω c' w).1,
            a.2.2 + (wordDraw S ω c' w).2)).sum := by
      funext ω
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      simp only [wordDraw, Function.update_self, wordDraw_update S ω c a.2 c' w hn'.1]
    rw [e2, joint_sum]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    dsimp only
    rw [step a.2, joint_mul]

end Rec
