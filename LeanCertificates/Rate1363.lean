import LeanCertificates.Law1363
import LeanCertificates.Templates
import LeanCertificates.Main

/-!
# Randomized gradient descent attains the exponent `1.3638061`

All hypotheses of `Rec.rate_of_system` are discharged for the 368-stop law.
-/

open Rec Power Law1363

namespace Rate1363

def gam : ℚ := 13638061 / 10 ^ 7
def U : ℕ := 2 ^ 100

/-- 64 binary digits of `1/γ`, rounded down and up. -/
def lo : List Bool := Data.digits 13638061 64 (10 ^ 7)
def hi : List Bool := Data.digits (2 ^ 64) 64 (10 ^ 7 * 2 ^ 64 / 13638061 + 1)

theorem lo_le : expo lo ≤ 1 / gam := by native_decide
theorem le_hi : 1 / gam ≤ expo hi := by native_decide

/-- Upper bound for `a^{1/γ}`, `0 < a ≤ 1`. -/
def up (a : ℚ) : ℚ := upPow U lo ⌈a * U⌉₊ U / U
/-- Lower bound for `a^{1/γ}`, `a > 0`. -/
def dn (a : ℚ) : ℚ := U / upPow U (if a ≤ 1 then hi else lo) ⌈1 / a * U⌉₊ U

theorem U_pos : 0 < U := by norm_num [U]

theorem ceil_le (a : ℚ) : (a : ℝ) ≤ (⌈a * U⌉₊ : ℝ) / U := by
  have hU : (0 : ℝ) < U := by exact_mod_cast U_pos
  rw [le_div_iff₀ hU]
  exact_mod_cast Nat.le_ceil (a * U)

theorem le_up {a : ℚ} (h0 : 0 < a) (h1 : a ≤ 1) : (a : ℝ) ^ (1 / (gam : ℝ)) ≤ up a := by
  have h := rpow_le U_pos lo (a := a) (β := 1 / (gam : ℝ)) (by exact_mod_cast h0)
    (by exact_mod_cast h1) (ceil_le a) (by exact_mod_cast lo_le)
  rw [up, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact h

theorem dn_le {a : ℚ} (h0 : 0 < a) : (dn a : ℝ) ≤ (a : ℝ) ^ (1 / (gam : ℝ)) := by
  have hU : (0 : ℝ) < U := by exact_mod_cast U_pos
  have ha : (0 : ℝ) < a := by exact_mod_cast h0
  set bs := if a ≤ 1 then hi else lo with hbs
  have hinv : (0 : ℝ) < ((1 / a : ℚ) : ℝ) := by push_cast; positivity
  have h1 := upPow_sound U_pos bs ((1 / a : ℚ) : ℝ) 1 _ U hinv (ceil_le (1 / a)) zero_le_one
    (by rw [div_self hU.ne'])
  rw [one_mul] at h1
  have h2 : ((1 / a : ℚ) : ℝ) ^ (1 / (gam : ℝ)) ≤ ((1 / a : ℚ) : ℝ) ^ ((expo bs : ℚ) : ℝ) := by
    by_cases h : a ≤ 1
    · rw [hbs, ite_eq_left h]
      refine Real.rpow_le_rpow_of_exponent_le ?_ (by exact_mod_cast le_hi)
      push_cast
      rw [le_div_iff₀ ha, one_mul]; exact_mod_cast h
    · rw [hbs, ite_eq_right h]
      refine Real.rpow_le_rpow_of_exponent_ge hinv ?_ (by exact_mod_cast lo_le)
      push_cast
      rw [div_le_iff₀ ha, one_mul]; exact_mod_cast (not_le.1 h).le
  have h3 := h2.trans h1
  have h4 : ((1 / a : ℚ) : ℝ) ^ (1 / (gam : ℝ)) = ((a : ℝ) ^ (1 / (gam : ℝ)))⁻¹ := by
    push_cast; rw [one_div (a : ℝ), Real.inv_rpow ha.le]
  rw [h4] at h3
  have hp : 0 < (a : ℝ) ^ (1 / (gam : ℝ)) := Real.rpow_pos_of_pos ha _
  have h5 := inv_anti₀ (inv_pos.2 hp) h3
  rw [inv_inv, inv_div] at h5
  rw [dn, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact h5

/-! ### Finite checks -/

def Q : ℚ := Tpl.mass 256
def rho : ℚ := 99 / 100
def calls (i : ℕ) : List ℕ := 0 :: (law.tails i ++ [law.n + i])
def fac : ℚ := (165 / 100 - 146 / 100) * dn Q

def basic : Bool := (List.range law.n).all fun i =>
  (calls i).all (fun k => decide (0 < law.a k ∧ law.a k ≤ rho))
  && (calls i).tail.all (fun k => decide (0 ≤ law.h k))
  && decide (law.a 0 + ((calls i).tail.map fun k => law.h k + law.a k).sum = 1)

def probs : Bool := decide (((List.range law.n).map law.q).sum = 1)

def wordsOk : Bool := (List.range law.n).all fun i =>
  let c := calls i
  let s := (c.map fun k => dn (law.a k)).sum
  decide (c.length ≤ 10) && decide ((c.length : ℚ) + 10 ≤ fac * s)
  && c.all fun k => decide ((c.length : ℚ) - 1 ≤ fac * (s - dn (law.a k)))

def workOk : Bool := decide (((List.range law.n).map fun i =>
  law.q i * ((calls i).map fun k => up (law.a k)).sum).sum ≤ 1)

def smallOk : Bool := decide (0 < Q) && (List.range 256).all fun i =>
  decide (i = 0 ∨ (0 < Tpl.mass i ∧ (i : ℚ) ≤ 146 / 100 * dn (Tpl.mass i)))

theorem basic_true : basic = true := by native_decide
theorem probs_true : probs = true := by native_decide
theorem words_true : wordsOk = true := by native_decide
theorem work_true : workOk = true := by native_decide
theorem small_true : smallOk = true := by native_decide

/-! ### The system -/

theorem cast_sum {ι : Type*} (l : List ι) (φ : ι → ℚ) :
    (((l.map φ).sum : ℚ) : ℝ) = (l.map fun i => (φ i : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem mem_out {o : ℝ × Word} (h : o ∈ law.rule.out) : ∃ i < law.n,
    o = ((law.q i : ℝ), (0, law.wordOf (law.tails i ++ [law.n + i]))) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, rfl⟩

theorem call_bounds {i k : ℕ} (hi : i < law.n) (hk : k ∈ calls i) :
    0 < law.a k ∧ law.a k ≤ rho := by
  have h := basic_true
  simp only [basic, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  exact (h i hi).1.1 k hk

theorem isCall {k : ℕ} (h : law.rule.IsCall k) : ∃ i < law.n, k ∈ calls i := by
  obtain ⟨o, ho, hk⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_out ho
  rw [law.calls_wordOf] at hk
  exact ⟨i, hi, hk⟩

theorem q_pos {i : ℕ} (hi : i < law.n) : 0 < law.q i := by
  have h := law_ok
  simp only [Cert.Data.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  exact (h.1.1.1.1.1.1.2 i hi).1

theorem rule_ok : law.rule.Ok rho := by
  have h := basic_true
  simp only [basic, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  constructor
  · intro o ho
    obtain ⟨i, hi, rfl⟩ := mem_out ho
    show (0 : ℝ) ≤ law.q i
    exact_mod_cast (q_pos hi).le
  · have hp := probs_true
    simp only [probs, decide_eq_true_eq] at hp
    have : (law.rule.out.map Prod.fst) = (List.range law.n).map fun i => (law.q i : ℝ) := by
      simp [Cert.Data.rule, Function.comp_def]
    rw [this, ← cast_sum, hp, Rat.cast_one]
  · intro o ho y hy
    obtain ⟨i, hi, rfl⟩ := mem_out ho
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    show (0 : ℝ) ≤ law.h c
    exact_mod_cast (h i hi).1.2 c hc
  · intro k hk
    obtain ⟨i, hi, hk⟩ := isCall hk
    show (0 : ℝ) < law.a k
    exact_mod_cast (call_bounds hi hk).1
  · intro k hk
    obtain ⟨i, hi, hk⟩ := isCall hk
    show (law.a k : ℝ) ≤ rho
    exact_mod_cast (call_bounds hi hk).2
  · intro o ho
    obtain ⟨i, hi, rfl⟩ := mem_out ho
    have h1 := congrArg (fun r : ℚ => (r : ℝ)) (h i hi).2
    simp only [Rat.cast_add, cast_sum, Rat.cast_one, calls, List.tail_cons] at h1
    simpa [Cert.Data.rule, Cert.Data.wordOf, Function.comp_def] using h1

theorem small (S : ℝ) (h0 : 0 < S) (hS : S ≤ Q) : ∃ L, IsLaw S L ∧ Cert.Prim () S L ∧
    ex L (fun d => (d.2 : ℝ)) ≤ 1 + 146 / 100 * S ^ (1 / (gam : ℝ)) := by
  classical
  have h := small_true
  simp only [smallOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have hex : ∃ n : ℕ, 1 ≤ n ∧ S ≤ Tpl.mass n := ⟨256, by norm_num, hS⟩
  set n := Nat.find hex with hn
  obtain ⟨h1, h2⟩ : 1 ≤ n ∧ S ≤ Tpl.mass n := Nat.find_spec hex
  have h3 : n ≤ 256 := Nat.find_min' hex ⟨by norm_num, hS⟩
  obtain ⟨l, l0, lm, ll, lp⟩ := Tpl.tpl_mass n h1 h3 S h0 h2
  have hS0 : 0 ≤ S ^ (1 / (gam : ℝ)) := Real.rpow_nonneg h0.le _
  refine ⟨[(1, (l, n))], ⟨by simp, by simpa using l0, by simpa using lm, by simpa using ll,
    by simp⟩, fun m f xs Hf x => by simpa using lp m f xs Hf x, ?_⟩
  simp only [ex_cons, ex_nil, one_mul, add_zero]
  by_cases hn1 : n = 1
  · rw [hn1]; push_cast; linarith
  · have h4 : ¬ (1 ≤ n - 1 ∧ S ≤ Tpl.mass (n - 1)) := Nat.find_min hex (by omega)
    have h5 : (Tpl.mass (n - 1) : ℝ) < S := not_le.1 fun h => h4 ⟨by omega, h⟩
    rcases h.2 (n - 1) (by omega) with h6 | ⟨h6, h7⟩
    · omega
    have h8 : (((n - 1 : ℕ) : ℚ) : ℝ) ≤ ((146 / 100 * dn (Tpl.mass (n - 1)) : ℚ) : ℝ) :=
      Rat.cast_le.2 h7
    push_cast [Nat.cast_sub h1] at h8
    have h9 := dn_le h6
    have h10 : (Tpl.mass (n - 1) : ℝ) ^ (1 / (gam : ℝ)) ≤ S ^ (1 / (gam : ℝ)) :=
      Real.rpow_le_rpow (by exact_mod_cast h6.le) h5.le (by norm_num [gam])
    linarith

theorem pow_sums {i : ℕ} (hi : i < law.n) :
    (((calls i).map fun k => dn (law.a k)).sum : ℝ)
      ≤ ((calls i).map fun k => (law.a k : ℝ) ^ (1 / (gam : ℝ))).sum := by
  rw [cast_sum]
  exact List.sum_le_sum fun k hk => dn_le (call_bounds hi hk).1

theorem pow_sums_erase {i k : ℕ} (hi : i < law.n) (hk : k ∈ calls i) :
    (((calls i).map fun k => dn (law.a k)).sum : ℝ) - dn (law.a k)
      ≤ ((calls i).map fun k => (law.a k : ℝ) ^ (1 / (gam : ℝ))).sum
        - (law.a k : ℝ) ^ (1 / (gam : ℝ)) := by
  rw [cast_sum, ← sub_nonneg]
  have e : ∀ l : List ℕ, (l.map fun k => (law.a k : ℝ) ^ (1 / (gam : ℝ))).sum
      - (l.map fun k => (dn (law.a k) : ℝ)).sum
      = (l.map fun k => (law.a k : ℝ) ^ (1 / (gam : ℝ)) - dn (law.a k)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  have h := List.single_le_sum
    (l := (calls i).map fun k => (law.a k : ℝ) ^ (1 / (gam : ℝ)) - dn (law.a k))
    (by simpa using fun k hk => dn_le (call_bounds hi hk).1) _ (List.mem_map_of_mem hk)
  rw [← e] at h
  linarith

theorem fac_le : (fac : ℝ) ≤ (165 / 100 - 146 / 100) * (Q : ℝ) ^ (1 / (gam : ℝ)) := by
  have h := small_true
  simp only [smallOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have := dn_le h.1
  simp only [fac]; push_cast; linarith

noncomputable def system : System Unit Cert.Prim (1 / (gam : ℝ)) (165 / 100) (165 / 100)
    (146 / 100) 10 Q rho where
  rule := fun _ => law.rule
  price := fun _ => 1
  ok := fun _ => rule_ok
  join := fun _ S hS C hC => Cert.join_sound law law_ok S hS C hC
  small := fun _ S h0 hS => small S h0 hS
  work := fun _ => by
    have h := work_true
    simp only [workOk, decide_eq_true_eq] at h
    have h' : ((((List.range law.n).map fun i =>
      law.q i * ((calls i).map fun k => up (law.a k)).sum).sum : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
      Rat.cast_le.2 h
    rw [cast_sum, Rat.cast_one] at h'
    refine le_trans ?_ h'
    simp only [Cert.Data.rule, List.map_map, mul_one]
    refine List.sum_le_sum fun i hi => ?_
    have hi' := List.mem_range.1 hi
    simp only [Function.comp, law.calls_wordOf]
    rw [Rat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast (q_pos hi').le)
    rw [cast_sum]
    exact List.sum_le_sum fun k hk => le_up (call_bounds hi' hk).1
      ((call_bounds hi' hk).2.trans (by norm_num [rho]))
  price_floor := fun _ => by norm_num
  words_len := fun _ o ho => by
    obtain ⟨i, hi, rfl⟩ := mem_out ho
    have h := words_true
    simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      at h
    rw [law.calls_wordOf]
    exact_mod_cast (h i hi).1.1
  words_none := fun _ o ho => by
    obtain ⟨i, hi, rfl⟩ := mem_out ho
    have h := words_true
    simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      at h
    rw [law.calls_wordOf]
    have h1 : (((calls i).length : ℚ) + 10 : ℚ) ≤ _ := (h i hi).1.2
    have h2 := (Rat.cast_le (K := ℝ)).2 h1
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at h2
    refine h2.trans (mul_le_mul fac_le (pow_sums hi) ?_ ?_)
    · rw [cast_sum]
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
      simp only [dn]; positivity
    · have : (0 : ℝ) ≤ Q := by
        have h := small_true
        simp only [smallOk, Bool.and_eq_true, decide_eq_true_eq] at h
        exact_mod_cast h.1.le
      have := Real.rpow_nonneg this (1 / (gam : ℝ))
      linarith
  words_one := fun _ o ho k hk => by
    obtain ⟨i, hi, rfl⟩ := mem_out ho
    have h := words_true
    simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      at h
    rw [law.calls_wordOf] at hk ⊢
    have h1 := (h i hi).2 k hk
    have h2 := (Rat.cast_le (K := ℝ)).2 h1
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] at h2
    have h0 : (0 : ℝ) ≤ fac := by simp only [fac, dn]; push_cast; positivity
    have hQ : (0 : ℝ) ≤ (165 / 100 - 146 / 100) * (Q : ℝ) ^ (1 / (gam : ℝ)) :=
      h0.trans fac_le
    have hnn : (0 : ℝ) ≤ ((calls i).map fun k => (law.a k : ℝ) ^ (1 / (gam : ℝ))).sum
        - (law.a k : ℝ) ^ (1 / (gam : ℝ)) := by
      refine sub_nonneg.2 (List.single_le_sum ?_ _ (List.mem_map_of_mem hk))
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_nonneg (by exact_mod_cast (call_bounds hi hj).1.le) _
    exact h2.trans ((mul_le_mul_of_nonneg_left (pow_sums_erase hi hk) h0).trans
      (mul_le_mul_of_nonneg_right fac_le hnn))

theorem root_ineq (S : ℝ) (L : WLaw) (h : Cert.Prim () S L) : RootIneq 0 S L := by
  intro hL n f xs Hf x
  have h1 := h n f xs Hf x
  rw [ex_eq_sum] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  simp only [IsLaw.toLaw, GD.prim]
  ring

end Rate1363

/-- **Theorem.** There are a constant `C` and, for every horizon `T ≥ 1`, a law on `T`
nonnegative stepsizes, such that gradient descent on every convex function with 1-Lipschitz
gradient, in every finite dimension, satisfies
`𝔼[f(x_T) - f(x*)] ≤ C ‖x₀ - x*‖² / T^1.3638061`. -/
theorem randomized_gd_rate_1_3638061 : RandomizedGDRate (13638061 / 10 ^ 7) := by
  have h := rate_of_system Rate1363.system () Rate1363.root_ineq le_rfl
    (by norm_num [Rate1363.gam]) (by norm_num) (by norm_num)
    (by
      have h := Rate1363.small_true
      simp only [Rate1363.smallOk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact_mod_cast h.1)
    (by norm_num [Rate1363.rho]) (by norm_num [Rate1363.rho]) (by norm_num)
  simpa [Rate1363.gam] using h

#print axioms randomized_gd_rate_1_3638061
