import LeanCertificates.Pointwise
import LeanCertificates.Joint
import LeanCertificates.Smooth

/-!
# A certified tree joins valid laws

The pointwise certificate is averaged over independent draws at all nodes. Each node primitive
has nonnegative average given the draws at the other nodes, since its start is then fixed.
-/

open scoped RealInnerProductSpace Gradient
open Finset GD Rec

namespace Cert

/-- The state inequality: the primitive is nonnegative on average, from every start. -/
def Prim (_ : Unit) (S : ℝ) (L : WLaw) : Prop :=
  ∀ (m : ℕ) (f : Eu m → ℝ) (xs : Eu m), SmoothConvex f xs → ∀ x : Eu m,
    0 ≤ ex L fun d => prim f (∇ f) x S d.1

namespace Data
variable (D : Data)

/-- Steps and calls after the first call, for the word that ends at stop `i`. -/
noncomputable def wordOf (l : List ℕ) : List (ℝ × ℕ) := l.map fun c => ((D.h c : ℝ), c)

noncomputable def rule : Rule Unit where
  out := (List.range D.n).map fun i => ((D.q i : ℝ), (0, D.wordOf (D.tails i ++ [D.n + i])))
  a := fun k => D.a k
  child := fun _ => ()

theorem calls_wordOf (c : ℕ) (l : List ℕ) : Word.calls (c, D.wordOf l) = c :: l := by
  simp [Word.calls, wordOf, Function.comp_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Start of the block at node `k` for given draws. -/
noncomputable def st (g : E → E) (S : ℝ) (x : E) (ω : Draws) (k : ℕ) : E :=
  if _h : D.par k < k then
    let z := run g (st g S x ω (D.par k)) (ω (D.par k)).1
    z - (S * D.h k) • g z
  else x
termination_by k

/-- End of the block at node `k`. -/
noncomputable def en (g : E → E) (S : ℝ) (x : E) (ω : Draws) (k : ℕ) : E :=
  run g (D.st g S x ω k) (ω k).1

theorem st_eq (g : E → E) (S x ω) {k : ℕ} (h : D.par k < k) : D.st g S x ω k
    = D.en g S x ω (D.par k) - (S * D.h k) • g (D.en g S x ω (D.par k)) := by
  rw [st, dite_eq_left h]; rfl

theorem st_update (g : E → E) (S x ω) (j : ℕ) (d : Draw) (k : ℕ) (hk : k ≤ j) :
    D.st g S x (Function.update ω j d) k = D.st g S x ω k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : D.par k < k
    · have h1 := ih _ h (by omega)
      rw [D.st_eq _ _ _ _ h, D.st_eq _ _ _ _ h, en, en, h1,
        Function.update_of_ne (by omega : D.par k ≠ j)]
    · rw [st, dite_eq_right h, st, dite_eq_right h]

/-- Energy and endpoint of a word, node by node. -/
theorem word_eval (f : E → ℝ) (g : E → E) (S : ℝ) (x : E) (ω : Draws) (t : ℕ) (l : List ℕ)
    (c : ℕ) (h : D.chain c (l ++ [t]) = true) :
    energy f g (D.st g S x ω c) (wordDraw S ω c (D.wordOf (l ++ [t]))).1
      = energy f g (D.st g S x ω c) (ω c).1
        + ((l ++ [t]).map fun d => energy f g (D.st g S x ω d) (ω d).1
          + (2 * (S * D.h d) * f (D.en g S x ω (D.par d))
            - (S * D.h d) ^ 2 * ‖g (D.en g S x ω (D.par d))‖ ^ 2)).sum ∧
    run g (D.st g S x ω c) (wordDraw S ω c (D.wordOf (l ++ [t]))).1 = D.en g S x ω t := by
  have one : ∀ (d : ℕ) (w : List (ℝ × ℕ)), D.par d = c → c < d →
      energy f g (D.st g S x ω c) (wordDraw S ω c (((D.h d : ℝ), d) :: w)).1
        = energy f g (D.st g S x ω c) (ω c).1
          + (2 * (S * D.h d) * f (D.en g S x ω c)
            - (S * D.h d) ^ 2 * ‖g (D.en g S x ω c)‖ ^ 2)
          + energy f g (D.st g S x ω d) (wordDraw S ω d w).1 ∧
      run g (D.st g S x ω c) (wordDraw S ω c (((D.h d : ℝ), d) :: w)).1
        = run g (D.st g S x ω d) (wordDraw S ω d w).1 := by
    intro d w hp hd
    have hs := D.st_eq g S x ω (k := d) (by omega)
    rw [hp] at hs
    constructor
    · simp only [wordDraw, energy_append, energy]
      rw [hs]; simp only [en]; ring
    · simp only [wordDraw, run_append, run]
      rw [hs]; rfl
  induction l generalizing c with
  | nil =>
    simp only [List.nil_append, chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := one t [] h.1.1 h.1.2.1
    simp only [List.nil_append, wordOf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h1, h2, h.1.1]
    simp only [wordDraw, en]
    constructor
    · ring
    · trivial
  | cons d l ih =>
    simp only [List.cons_append, chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := one d (D.wordOf (l ++ [t])) h.1.1 h.1.2.1
    have one' := fun (e : ℕ) (w : List (ℝ × ℕ)) (hp : D.par e = d) (he : d < e) => by
      have hs := D.st_eq g S x ω (k := e) (by omega)
      rw [hp] at hs
      exact (⟨by
        simp only [wordDraw, energy_append, energy]
        rw [hs]; simp only [en]; ring, by
        simp only [wordDraw, run_append, run]
        rw [hs]; rfl⟩ :
        energy f g (D.st g S x ω d) (wordDraw S ω d (((D.h e : ℝ), e) :: w)).1
          = energy f g (D.st g S x ω d) (ω d).1
            + (2 * (S * D.h e) * f (D.en g S x ω d)
              - (S * D.h e) ^ 2 * ‖g (D.en g S x ω d)‖ ^ 2)
            + energy f g (D.st g S x ω e) (wordDraw S ω e w).1 ∧
        run g (D.st g S x ω d) (wordDraw S ω d (((D.h e : ℝ), e) :: w)).1
          = run g (D.st g S x ω e) (wordDraw S ω e w).1)
    obtain ⟨h3, h4⟩ := ih d h.2 one'
    have e : D.wordOf (d :: l ++ [t]) = ((D.h d : ℝ), d) :: D.wordOf (l ++ [t]) := by
      simp [wordOf]
    rw [e, h1, h2, h3, h4]
    refine ⟨?_, rfl⟩
    simp only [List.cons_append, List.map_cons, List.sum_cons, h.1.1]
    ring

end Data

/-- The normalized realization behind a possible joint draw. -/
noncomputable def realize (D : Data) {m : ℕ} {f : Eu m → ℝ} {xs : Eu m} (Hf : SmoothConvex f xs)
    {S : ℝ} (hS : 0 < S) (x : Eu m) (ω : Draws) (hp : ∀ k, 0 < k → k < 2 * D.n → D.par k < k)
    (h0 : ∀ k < 2 * D.n, ∀ t ∈ (ω k).1, 0 ≤ t)
    (hm : ∀ k < 2 * D.n, (ω k).1.sum = (D.a k : ℝ) * S) : Real D (Eu m) where
  F := fun v => S * f v
  G := fun v => S • ∇ f v
  z := D.en (∇ f) S x ω
  e := fun k => energy f (∇ f) (D.st (∇ f) S x ω k) (ω k).1
  support := fun v w => by
    have := mul_le_mul_of_nonneg_left (Hf.support v w) hS.le
    rw [inner_smul_left]
    simp only [conj_trivial]
    linarith
  upper := fun k hk hk2 y => by
    have h := upper_nonneg f (∇ f) Hf.support y (ω k).1 (h0 k hk2) (D.st (∇ f) S x ω k)
    rw [hm k hk2] at h
    have e := D.st_eq (∇ f) S x ω (hp k hk hk2)
    have e2 : (D.h k : ℝ) • S • ∇ f (D.en (∇ f) S x ω (D.par k))
        = (S * D.h k) • ∇ f (D.en (∇ f) S x ω (D.par k)) := by rw [smul_smul, mul_comm]
    rw [e2, ← e]
    have e3 : run (∇ f) (D.st (∇ f) S x ω k) (ω k).1 = D.en (∇ f) S x ω k := rfl
    rw [e3] at h
    linarith

/-- **Soundness of the join.** -/
theorem join_sound (D : Data) (hok : D.ok = true) (S : ℝ) (hS : 0 < S) (C : ℕ → WLaw)
    (hC : ∀ k, D.rule.IsCall k → IsLaw (D.rule.a k * S) (C k) ∧ Prim () (D.rule.a k * S) (C k)) :
    Prim () S (D.rule.law S C) := by
  intro m f xs Hf x
  have hok' := hok
  simp only [Data.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hX⟩, hch⟩, hpt⟩, hpi⟩, hsg⟩, hU⟩, hCC⟩, he⟩, hl⟩, htri⟩, hz⟩ := hok'
  have hp : ∀ k, 0 < k → k < 2 * D.n → D.par k < k := by
    intro k h0 hk
    by_cases h : k < D.n
    · rcases hpi k h with h1 | h1 <;> omega
    · have := hpt (k - D.n) (by omega)
      rw [show D.n + (k - D.n) = k by omega] at this
      omega
  -- every node is called
  have hcall : ∀ k, k < 2 * D.n → D.rule.IsCall k := by
    intro k hk
    have mk : ∀ i, i < D.n → k ∈ 0 :: (D.tails i ++ [D.n + i]) → D.rule.IsCall k := by
      intro i hi hki
      refine ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, ?_⟩
      rw [D.calls_wordOf]; exact hki
    by_cases h : k < D.n
    · rcases hpi k h with h1 | h1
      · exact mk 0 hn (by simp [h1])
      · exact mk k h (by simp [h1.2])
    · exact mk (k - D.n) (by omega) (by simp; omega)
  have hlaw : ∀ k < 2 * D.n, IsLaw ((D.a k : ℝ) * S) (C k) := fun k hk => (hC k (hcall k hk)).1
  have hprim : ∀ k < 2 * D.n, Prim () ((D.a k : ℝ) * S) (C k) := fun k hk =>
    (hC k (hcall k hk)).2
  set all := List.range (2 * D.n) with hall
  have hnd : all.Nodup := List.nodup_range
  have hw0 : ∀ k ∈ all, ∀ a ∈ C k, 0 ≤ a.1 := fun k hk => (hlaw k (List.mem_range.1 hk)).nonneg
  have hw1 : ∀ k ∈ all, ex (C k) (fun _ => 1) = 1 := fun k hk =>
    (hlaw k (List.mem_range.1 hk)).total
  -- some possible draw
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, Possible C all ω := by
    have : ∀ k, ∃ d : Draw, k ∈ all → ∃ a ∈ C k, a.2 = d := by
      intro k
      by_cases hk : k ∈ all
      · have h1 := hw1 k hk
        cases hc : C k with
        | nil => rw [hc] at h1; simp at h1
        | cons a L => exact ⟨a.2, fun _ => ⟨a, by simp, rfl⟩⟩
      · exact ⟨([], 0), fun h => absurd h hk⟩
    choose ω hω using this
    exact ⟨ω, fun k hk => hω k hk⟩
  let g := ∇ f
  let node : ℕ → Draws → ℝ := fun k ω => prim f g (D.st g S x ω k) (D.a k * S) (ω k).1
  have hnode : ∀ k < 2 * D.n, 0 ≤ joint C all (node k) ω₀ := by
    intro k hk
    refine joint_nonneg hw0 (List.mem_range.2 hk) hnd (fun ω _ => ?_) ω₀ hω₀
    have h1 := hprim k hk m f xs Hf (D.st g S x ω k)
    have e : avg C k (node k) ω
        = ex (C k) fun d => prim f g (D.st g S x ω k) (D.a k * S) d.1 := by
      refine ex_congr fun a _ => ?_
      simp only [node, D.st_update g S x ω k a.2 k le_rfl, Function.update_self]
    rw [e]; exact h1
  let word : ℕ → Draws → ℝ := fun i ω =>
    prim f g x S (wordDraw S ω 0 (D.wordOf (D.tails i ++ [D.n + i]))).1
  -- the law of a word is a marginal of the joint law
  have hword : ∀ i < D.n, ex (wordLaw S C 0 (D.wordOf (D.tails i ++ [D.n + i])))
      (fun d => prim f g x S d.1) = joint C all (word i) ω₀ := by
    intro i hi
    have hm := Real.chain_mem 0 _ (hch i hi)
    have hinc : ∀ (l : List ℕ) (c : ℕ), D.chain c l = true → (c :: l).Nodup := by
      intro l
      induction l with
      | nil => simp
      | cons d l ih =>
        intro c h
        have h' := h
        simp only [Data.chain, Bool.and_eq_true, decide_eq_true_eq] at h
        refine List.nodup_cons.2 ⟨fun hc => ?_, ih d h.2⟩
        exact lt_irrefl _ (Real.chain_mem c _ h' c hc).1
    have hnd' : (Word.calls (0, D.wordOf (D.tails i ++ [D.n + i]))).Nodup := by
      rw [D.calls_wordOf]; exact hinc _ _ (hch i hi)
    rw [ex_wordLaw S (fun d => prim f g x S d.1) 0 _ hnd' ω₀]
    refine (congrFun (joint_marginal hnd hnd' ?_ hw1 fun k _ hk ω d => ?_) ω₀).symm
    · intro k hk
      rw [D.calls_wordOf] at hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact List.mem_range.2 (by omega)
      · exact List.mem_range.2 (hm k hk).2.2
    · rw [wordDraw_update S ω k d 0 _ hk]
  -- pointwise inequality on possible draws
  have hpw : ∀ ω, Possible C all ω →
      ((List.range D.n).map fun k => (D.pi k : ℝ) * node k ω).sum
        + ((List.range D.n).map fun i => (D.q i / D.a (D.n + i) ^ 2 : ℝ) * node (D.n + i) ω).sum
      ≤ ((List.range D.n).map fun i => (D.q i : ℝ) * word i ω).sum := by
    intro ω hω
    have h0 : ∀ k < 2 * D.n, ∀ t ∈ (ω k).1, 0 ≤ t := by
      intro k hk
      obtain ⟨a, ha, e⟩ := hω k (List.mem_range.2 hk)
      rw [← e]; exact (hlaw k hk).steps a ha
    have hm : ∀ k < 2 * D.n, (ω k).1.sum = (D.a k : ℝ) * S := by
      intro k hk
      obtain ⟨a, ha, e⟩ := hω k (List.mem_range.2 hk)
      rw [← e]; exact (hlaw k hk).mass a ha
    let R := realize D Hf hS x ω hp h0 hm
    have hR := R.pointwise hok
    have nrm : ∀ v : Eu m, ‖S • v‖ ^ 2 = S ^ 2 * ‖v‖ ^ 2 := fun v => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e1 : ∀ k, R.node k = node k ω := by
      intro k
      show energy f g (D.st g S x ω k) (ω k).1 - 2 * (D.a k : ℝ) * (S * f (D.en g S x ω k))
        - (D.a k : ℝ) ^ 2 * ‖S • g (D.en g S x ω k)‖ ^ 2 = _
      rw [nrm]
      simp only [node, prim, Data.en]
      ring
    have e2 : ∀ i ∈ range D.n, (D.q i : ℝ) * R.word i = D.q i * word i ω := by
      intro i hi
      obtain ⟨h1, h2⟩ := D.word_eval f g S x ω (D.n + i) (D.tails i) 0 (hch i (mem_range.1 hi))
      have hx : D.st g S x ω 0 = x := by rw [Data.st, dite_eq_right (by omega)]
      rw [hx] at h1 h2
      have est : ∀ c, R.step c = 2 * (S * D.h c) * f (D.en g S x ω (D.par c))
          - (S * D.h c) ^ 2 * ‖g (D.en g S x ω (D.par c))‖ ^ 2 := by
        intro c
        show 2 * (D.h c : ℝ) * (S * f (D.en g S x ω (D.par c)))
          - (D.h c : ℝ) ^ 2 * ‖S • g (D.en g S x ω (D.par c))‖ ^ 2 = _
        rw [nrm]; ring
      have ee : ∀ c, R.e c = energy f g (D.st g S x ω c) (ω c).1 := fun _ => rfl
      have eF : R.F (R.z (D.n + i)) = S * f (D.en g S x ω (D.n + i)) := rfl
      have eG : ‖R.G (R.z (D.n + i))‖ ^ 2 = S ^ 2 * ‖g (D.en g S x ω (D.n + i))‖ ^ 2 := nrm _
      congr 1
      simp only [word, prim]
      rw [h1, h2, Real.word, eF, eG]
      simp only [ee, est, hx, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      ring
    rw [sum_congr rfl e2] at hR
    simp only [e1] at hR
    simpa only [Real.list_sum_range] using hR
  -- average
  have hfin := joint_mono hw0 all (fun k hk => hk) hpw ω₀ hω₀
  rw [joint_add] at hfin
  simp only [joint_sum, joint_mul] at hfin
  have hlow : 0 ≤ ((List.range D.n).map fun k => (D.pi k : ℝ) * joint C all (node k) ω₀).sum
      + ((List.range D.n).map fun i =>
        (D.q i / D.a (D.n + i) ^ 2 : ℝ) * joint C all (node (D.n + i)) ω₀).sum := by
    refine add_nonneg (List.sum_nonneg fun y hy => ?_) (List.sum_nonneg fun y hy => ?_)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      have hk' := List.mem_range.1 hk
      exact mul_nonneg (by exact_mod_cast (hsg k hk').2.2.2.2) (hnode k (by omega))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have hi' := List.mem_range.1 hi
      have hq : (0 : ℝ) < D.q i := by exact_mod_cast (hsg i hi').1
      exact mul_nonneg (by positivity) (hnode _ (by omega))
  rw [ex_law]
  have eout : (D.rule.out.map fun o => o.1 * ex (wordLaw S C o.2.1 o.2.2)
      fun d => prim f (∇ f) x S d.1).sum
      = ((List.range D.n).map fun i => (D.q i : ℝ) * joint C all (word i) ω₀).sum := by
    simp only [Data.rule, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    simp only [Function.comp]
    rw [← hword i (List.mem_range.1 hi)]
  rw [eout]
  exact hlow.trans hfin

end Cert
