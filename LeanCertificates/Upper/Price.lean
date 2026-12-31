import LeanCertificates.Upper.Model

/-!
# The price function

`Tab.V T c d` is the price of label `c` at allowance `d`: a power of `d` below the first knot,
piecewise linear between the knots, constant after the last knot. All table entries are integers
over `SC = 10^18`. The main result `edge_sound` bounds the price along a segment by a chord.
-/

open Finset

namespace Rec

def SC : ℕ := 10 ^ 18
def tauQ : ℚ := 443 / 65536
def bitsT : List Bool := (List.range 16).map fun i => (443 * 2 ^ (i + 1) / 65536) % 2 = 1

theorem bitsT_eq : Power.expo bitsT = tauQ := by native_decide

theorem SCpos : (0 : ℝ) < SC := by norm_num [SC]

structure Tab where
  g : Array ℕ
  p : Array (Array ℕ)

def Tab.K (T : Tab) : ℕ := T.g.size
def Tab.G (T : Tab) (m : ℕ) : ℕ := T.g.getD m 0
def Tab.P (T : Tab) (c m : ℕ) : ℕ := (T.p.getD c #[]).getD m 0

def Tab.ok (T : Tab) : Bool :=
  decide (2 ≤ T.K ∧ 0 < T.G 0) && (List.range (T.K - 1)).all (fun m => decide (T.G m < T.G (m + 1)))
  && (List.range T.p.size).all fun c =>
    (List.range (T.K - 1)).all fun m => decide (T.P c (m + 1) ≤ T.P c m)

/-- `b` knots are at most `x`. -/
def Tab.Loc (T : Tab) (b : ℕ) (x : ℝ) : Prop :=
  b ≤ T.K ∧ (∀ q < b, (T.G q : ℝ) ≤ x) ∧ ∀ q < T.K, b ≤ q → x < T.G q

noncomputable def Tab.B (T : Tab) (x : ℝ) : ℕ := ((range T.K).filter fun q => (T.G q : ℝ) ≤ x).card

theorem Tab.Loc.eq {T : Tab} {b : ℕ} {x : ℝ} (h : T.Loc b x) : T.B x = b := by
  have : (range T.K).filter (fun q => (T.G q : ℝ) ≤ x) = range b := by
    ext q
    simp only [mem_filter, mem_range]
    refine ⟨fun h1 => ?_, fun h1 => ⟨by have := h.1; omega, h.2.1 q h1⟩⟩
    by_contra h2
    exact absurd h1.2 (not_le.2 (h.2.2 q h1.1 (by omega)))
  rw [Tab.B, this, card_range]

/-- Price in units `1 / SC`, as a function of the allowance in the same units. -/
noncomputable def Tab.W (T : Tab) (c : ℕ) (x : ℝ) : ℝ :=
  if T.B x = 0 then T.P c 0 * |T.G 0 / x| ^ (tauQ : ℝ)
  else if T.B x = T.K then T.P c (T.K - 1)
  else T.P c (T.B x - 1) - (T.P c (T.B x - 1) - T.P c (T.B x) : ℝ)
    * ((x - T.G (T.B x - 1)) / (T.G (T.B x) - T.G (T.B x - 1)))

noncomputable def Tab.V (T : Tab) (c : ℕ) (d : ℝ) : ℝ := T.W c (d * SC) / SC

section
variable {T : Tab}

structure Tab.Ok (T : Tab) : Prop where
  K2 : 2 ≤ T.K
  g0 : 0 < T.G 0
  mono : ∀ m, m + 1 < T.K → T.G m < T.G (m + 1)
  anti : ∀ c m, m + 1 < T.K → T.P c (m + 1) ≤ T.P c m

theorem Tab.ok_ok (h : T.ok = true) : T.Ok := by
  simp only [Tab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun m hm => h3 m (by omega), fun c m hm => ?_⟩
  by_cases hc : c < T.p.size
  · exact h4 c hc m (by omega)
  · simp [Tab.P, Array.getD, hc]

theorem Tab.Ok.lt (h : T.Ok) {m n : ℕ} (hmn : m < n) (hn : n < T.K) : T.G m < T.G n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h1 | rfl
    · exact (ih h1 (by omega)).trans (h.mono n hn)
    · exact h.mono _ hn

theorem Tab.Ok.le (h : T.Ok) {m n : ℕ} (hmn : m ≤ n) (hn : n < T.K) : T.G m ≤ T.G n := by
  rcases hmn.eq_or_lt with rfl | h1
  exacts [le_rfl, (h.lt h1 hn).le]

theorem Tab.Ok.ple (h : T.Ok) (c : ℕ) {m n : ℕ} (hmn : m ≤ n) (hn : n < T.K) :
    T.P c n ≤ T.P c m := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_iff.2 hmn) with h1 | rfl
    · exact (h.anti c n hn).trans (ih (by omega) (by omega))
    · exact le_rfl

theorem Tab.Ok.loc (h : T.Ok) {b : ℕ} {x : ℝ} (hb : b ≤ T.K) (h1 : b = 0 ∨ (T.G (b - 1) : ℝ) ≤ x)
    (h2 : b = T.K ∨ x < T.G b) : T.Loc b x := by
  refine ⟨hb, fun q hq => ?_, fun q hq hbq => ?_⟩
  · refine le_trans ?_ (h1.resolve_left (by omega))
    exact_mod_cast h.le (by omega) (by omega)
  · refine lt_of_lt_of_le (h2.resolve_left (by omega)) ?_
    exact_mod_cast h.le hbq hq

theorem Tab.Ok.exists_loc (h : T.Ok) (x : ℝ) : ∃ b, T.Loc b x := by
  by_cases h0 : ∃ q, q < T.K ∧ x < T.G q
  · classical
    have hs := Nat.find_spec h0
    refine ⟨Nat.find h0, hs.1.le, fun q hq => ?_, fun q hq hb => ?_⟩
    · have := Nat.find_min h0 hq
      push Not at this
      exact this (by omega)
    · refine lt_of_lt_of_le hs.2 ?_
      exact_mod_cast h.le hb hq
  · push Not at h0
    exact ⟨T.K, le_rfl, h0, fun q hq h => absurd h (by omega)⟩

theorem W_zero (h : T.Ok) (c : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ T.G 0) :
    T.W c x = T.P c 0 * (T.G 0 / x) ^ (tauQ : ℝ) := by
  have hg : (0 : ℝ) < T.G 0 := by exact_mod_cast h.g0
  rcases h1.eq_or_lt with rfl | h1
  · have hb := (h.loc (b := 1) (x := (T.G 0 : ℝ)) (by have := h.K2; omega) (Or.inr le_rfl)
      (Or.inr (by exact_mod_cast h.mono 0 (by have := h.K2; omega)))).eq
    rw [Tab.W, hb, ite_eq_right one_ne_zero, ite_eq_right (by have := h.K2; omega), div_self hg.ne',
      Real.one_rpow]
    simp
  · have hb := (h.loc (b := 0) (Nat.zero_le _) (Or.inl rfl) (Or.inr h1)).eq
    rw [Tab.W, ite_eq_left hb, abs_of_pos (div_pos hg h0)]

theorem W_last (h : T.Ok) (c : ℕ) {x : ℝ} (h1 : (T.G (T.K - 1) : ℝ) ≤ x) :
    T.W c x = T.P c (T.K - 1) := by
  have hb := (h.loc (b := T.K) le_rfl (Or.inr h1) (Or.inl rfl)).eq
  rw [Tab.W, ite_eq_right (by have := h.K2; omega), ite_eq_left hb]

theorem W_mid (h : T.Ok) (c : ℕ) {m : ℕ} (hm : m + 1 < T.K) {x : ℝ} (h0 : (T.G m : ℝ) ≤ x)
    (h1 : x ≤ T.G (m + 1)) : T.W c x = T.P c m - (T.P c m - T.P c (m + 1) : ℝ)
      * ((x - T.G m) / (T.G (m + 1) - T.G m)) := by
  have hg : (0 : ℝ) < T.G (m + 1) - T.G m := by
    have : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
    linarith
  rcases h1.eq_or_lt with rfl | h1
  · rw [div_self hg.ne', mul_one, sub_sub_cancel]
    by_cases hk : m + 2 = T.K
    · rw [W_last h c (by rw [show T.K - 1 = m + 1 by omega])]
      rw [show T.K - 1 = m + 1 by omega]
    · have hb := (h.loc (b := m + 2) (x := (T.G (m + 1) : ℝ)) (by omega) (Or.inr le_rfl)
        (Or.inr (by exact_mod_cast h.mono (m + 1) (by omega)))).eq
      rw [Tab.W, hb, ite_eq_right (by omega), ite_eq_right hk]
      simp
  · have hb := (h.loc (b := m + 1) (by omega) (Or.inr h0) (Or.inr h1)).eq
    rw [Tab.W, hb, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

/-- Every positive number lies in one of the pieces. -/
theorem pieces (h : T.Ok) (x : ℝ) : x ≤ T.G 0 ∨ (T.G (T.K - 1) : ℝ) ≤ x ∨
    ∃ m, m + 1 < T.K ∧ (T.G m : ℝ) ≤ x ∧ x ≤ T.G (m + 1) := by
  obtain ⟨b, h1, h2, h3⟩ := h.exists_loc x
  have := h.K2
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact Or.inl (h3 0 (by omega) le_rfl).le
  · rcases h1.eq_or_lt with rfl | h1
    · exact Or.inr (Or.inl (h2 _ (by omega)))
    · refine Or.inr (Or.inr ⟨b - 1, by omega, h2 _ (by omega), ?_⟩)
      rw [show b - 1 + 1 = b by omega]; exact (h3 b h1 le_rfl).le

theorem frac_mem {a b x : ℝ} (hab : a < b) (h0 : a ≤ x) (h1 : x ≤ b) :
    0 ≤ (x - a) / (b - a) ∧ (x - a) / (b - a) ≤ 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem W_mid_mem (h : T.Ok) (c : ℕ) {m : ℕ} (hm : m + 1 < T.K) {x : ℝ} (h0 : (T.G m : ℝ) ≤ x)
    (h1 : x ≤ T.G (m + 1)) : (T.P c (m + 1) : ℝ) ≤ T.W c x ∧ T.W c x ≤ T.P c m := by
  have hg : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
  have hp : (T.P c (m + 1) : ℝ) ≤ T.P c m := by exact_mod_cast h.anti c m hm
  obtain ⟨a, b⟩ := frac_mem hg h0 h1
  rw [W_mid h c hm h0 h1]
  constructor <;> nlinarith

theorem W_zero_ge (h : T.Ok) (c : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ T.G 0) :
    (T.P c 0 : ℝ) ≤ T.W c x := by
  rw [W_zero h c h0 h1]
  refine le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow ?_ (by norm_num [tauQ]))
  exact (one_le_div h0).2 h1

theorem W_anti (h : T.Ok) (c : ℕ) {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) : T.W c y ≤ T.W c x := by
  have hK := h.K2
  have hP : ∀ {m n : ℕ}, m ≤ n → n < T.K → (T.P c n : ℝ) ≤ T.P c m := fun a b => by
    exact_mod_cast h.ple c a b
  have hG : ∀ {m n : ℕ}, m < T.K → n < T.K → (T.G m : ℝ) < T.G n → m < n := fun {m n} a b h' => by
    by_contra h2
    have : T.G n ≤ T.G m := h.le (by omega) a
    exact absurd h' (not_lt.2 (by exact_mod_cast this))
  rcases pieces h y with hy | hy | ⟨n, hn, hy, hy'⟩
  · rw [W_zero h c (h0.trans_le hxy) hy, W_zero h c h0 (hxy.trans hy)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (Nat.cast_nonneg _) (h0.trans_le hxy).le) ?_ (by norm_num [tauQ]))
      (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 hxy
  · rw [W_last h c hy]
    rcases pieces h x with hx | hx | ⟨m, hm, hx, hx'⟩
    · exact (hP (Nat.zero_le _) (by omega)).trans (W_zero_ge h c h0 hx)
    · rw [W_last h c hx]
    · exact (hP (by omega) (by omega)).trans (W_mid_mem h c hm hx hx').1
  · have a1 := (W_mid_mem h c hn hy hy').2
    rcases pieces h x with hx | hx | ⟨m, hm, hx, hx'⟩
    · exact a1.trans ((hP (Nat.zero_le _) (by omega)).trans (W_zero_ge h c h0 hx))
    · have : (T.G (n + 1) : ℝ) ≤ T.G (T.K - 1) := by exact_mod_cast h.le (by omega) (by omega)
      have e : x = y := by linarith
      rw [e]
    · rcases lt_trichotomy m n with h1 | rfl | h1
      · exact a1.trans ((hP (by omega) (by omega)).trans (W_mid_mem h c hm hx hx').1)
      · rw [W_mid h c hn hy hy', W_mid h c hn hx hx']
        have hg : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
        have hp : (T.P c (m + 1) : ℝ) ≤ T.P c m := hP (by omega) hm
        have : (x - T.G m) / (T.G (m + 1) - T.G m : ℝ) ≤ (y - T.G m) / (T.G (m + 1) - T.G m) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ T.P c m - T.P c (m + 1))
        linarith
      · have : (T.G (n + 1) : ℝ) ≤ T.G m := by exact_mod_cast h.le (by omega) (by omega)
        have e : x = y := by linarith
        rw [e]

theorem W_nonneg (h : T.Ok) (c : ℕ) (x : ℝ) : 0 ≤ T.W c x := by
  obtain ⟨b, hb⟩ := h.exists_loc x
  by_cases h0 : T.B x = 0
  · rw [Tab.W, ite_eq_left h0]; positivity
  · rw [hb.eq] at h0
    rcases hb.1.eq_or_lt with h1 | h1
    · rw [W_last h c (hb.2.1 _ (by omega))]; positivity
    · have := (W_mid_mem h c (m := b - 1) (by omega) (hb.2.1 _ (by omega))
        (by rw [show b - 1 + 1 = b by omega]; exact (hb.2.2 b h1 le_rfl).le)).1
      exact (Nat.cast_nonneg _).trans this

theorem V_nonneg (h : T.Ok) (c : ℕ) (d : ℝ) : 0 ≤ T.V c d := div_nonneg (W_nonneg h c _) SCpos.le

/-! ### Chords -/

theorem conv_piece {F : ℝ → ℝ} {s : Set ℝ} (hF : ConvexOn ℝ s F) {l r z α β : ℝ} (hl : l ∈ s)
    (hr : r ∈ s) (h1 : l ≤ z) (h2 : z ≤ r) (a1 : F l ≤ α * l + β) (a2 : F r ≤ α * r + β) :
    F z ≤ α * z + β := by
  rcases h1.eq_or_lt with rfl | h1
  · exact a1
  have hlr : 0 < r - l := by linarith
  set θ := (z - l) / (r - l) with hθ
  have t0 : 0 ≤ θ := div_nonneg (by linarith) hlr.le
  have t1 : θ ≤ 1 := (div_le_one hlr).2 (by linarith)
  have e : z = (1 - θ) • l + θ • r := by
    simp only [smul_eq_mul, hθ]; field_simp; ring
  have := hF.2 hl hr (by linarith : 0 ≤ 1 - θ) t0 (by ring)
  rw [← e] at this
  simp only [smul_eq_mul] at this e
  have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 - θ)
  have b2 := mul_le_mul_of_nonneg_left a2 t0
  have : F z ≤ (1 - θ) * (α * l + β) + θ * (α * r + β) := by linarith
  refine this.trans (le_of_eq ?_)
  rw [e]; ring

theorem convex_neg_rpow {τ : ℝ} (hτ : 0 ≤ τ) : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ (-τ) := by
  have h1 : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => τ • -Real.log x :=
    (strictConcaveOn_log_Ioi.concaveOn.neg).smul hτ
  refine ⟨h1.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h2 := h1.2 hx hy ha hb hab
  have hz : (0 : ℝ) < a • x + b • y := h1.1 hx hy ha hb hab
  have e : ∀ z : ℝ, 0 < z → z ^ (-τ) = Real.exp (τ • -Real.log z) := fun z hz => by
    rw [Real.rpow_def_of_pos hz, smul_eq_mul]; ring_nf
  simp only
  rw [e _ hz, e _ hx, e _ hy]
  exact (Real.exp_le_exp.2 h2).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

theorem convex_pow {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) {g : ℝ} (hg : 0 ≤ g) :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => A * (g / x) ^ τ := by
  have h := (convex_neg_rpow hτ).smul (mul_nonneg hA (Real.rpow_nonneg hg τ))
  refine h.congr fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  simp only [smul_eq_mul]
  rw [Real.div_rpow hg hx'.le, Real.rpow_neg hx'.le]; ring

theorem convex_line (a b : ℝ) : ConvexOn ℝ Set.univ fun x : ℝ => a * x + b :=
  ⟨convex_univ, fun x _ y _ s t _ _ hst => by
    simp only [smul_eq_mul]
    have : b = (s + t) * b := by rw [hst, one_mul]
    nlinarith⟩

theorem chord (h : T.Ok) (c : ℕ) {x y α β : ℝ} (hx : 0 < x) (a1 : T.W c x ≤ α * x + β)
    (a2 : T.W c y ≤ α * y + β)
    (a3 : ∀ q < T.K, x < T.G q → (T.G q : ℝ) < y → (T.P c q : ℝ) ≤ α * T.G q + β) {z : ℝ}
    (hz : x ≤ z) (hz' : z ≤ y) : T.W c z ≤ α * z + β := by
  have hK := h.K2
  have hval : ∀ q < T.K, T.W c (T.G q) = T.P c q := fun q hq => by
    rcases Nat.lt_or_ge (q + 1) T.K with h1 | h1
    · rw [W_mid h c h1 le_rfl (by exact_mod_cast (h.mono q h1).le)]; simp
    · obtain rfl : q = T.K - 1 := by omega
      exact W_last h c le_rfl
  -- endpoints of a piece
  have left : ∀ q < T.K, (T.G q : ℝ) ≤ z → T.W c (max x (T.G q)) ≤ α * max x (T.G q) + β :=
    fun q hq h1 => by
      rcases le_or_gt (T.G q : ℝ) x with h2 | h2
      · rw [max_eq_left h2]; exact a1
      · rw [max_eq_right h2.le, hval q hq]
        rcases (h1.trans hz').eq_or_lt with h3 | h3
        · rw [← hval q hq, h3]; exact a2
        · exact a3 q hq h2 h3
  have right : ∀ q < T.K, z ≤ (T.G q : ℝ) → T.W c (min y (T.G q)) ≤ α * min y (T.G q) + β :=
    fun q hq h1 => by
      rcases le_or_gt y (T.G q : ℝ) with h2 | h2
      · rw [min_eq_left h2]; exact a2
      · rw [min_eq_right h2.le, hval q hq]
        rcases (hz.trans h1).eq_or_lt with h3 | h3
        · rw [← hval q hq, ← h3]; exact a1
        · exact a3 q hq h3 h2
  rcases pieces h z with h1 | h1 | ⟨m, hm, h1, h1'⟩
  · have cv := convex_pow (A := T.P c 0) (τ := (tauQ : ℝ)) (g := T.G 0) (Nat.cast_nonneg _)
      (by norm_num [tauQ]) (Nat.cast_nonneg _)
    have hr : 0 < min y (T.G 0 : ℝ) := lt_min (by linarith) (by linarith)
    rw [W_zero h c (by linarith) h1]
    refine conv_piece cv (l := x) (r := min y (T.G 0)) hx hr hz (le_min hz' h1) ?_ ?_
    · rw [← W_zero h c hx (hz.trans h1)]; exact a1
    · rw [← W_zero h c hr (min_le_right _ _)]; exact right 0 (by omega) h1
  · rw [W_last h c h1]
    have e1 := left _ (by omega : T.K - 1 < T.K) h1
    rw [W_last h c (le_max_right _ _)] at e1
    rw [W_last h c (h1.trans hz')] at a2
    have := conv_piece (F := fun _ => (T.P c (T.K - 1) : ℝ)) (convexOn_const _ convex_univ)
      (Set.mem_univ _) (Set.mem_univ _) (max_le hz h1) hz' e1 a2
    exact this
  · have e1 := left m (by omega) h1
    have e2 := right (m + 1) hm h1'
    have hg : (T.G m : ℝ) < T.G (m + 1) := by exact_mod_cast h.mono m hm
    have l2 : max x (T.G m : ℝ) ≤ T.G (m + 1) := max_le (hz.trans h1') hg.le
    have r2 : (T.G m : ℝ) ≤ min y (T.G (m + 1)) := le_min (h1.trans hz') hg.le
    rw [W_mid h c hm (le_max_right _ _) l2] at e1
    rw [W_mid h c hm r2 (min_le_right _ _)] at e2
    rw [W_mid h c hm h1 h1']
    set u : ℝ := T.G (m + 1) - T.G m with hu
    set s : ℝ := T.P c m - T.P c (m + 1)
    have key : ∀ v : ℝ, (T.P c m : ℝ) - s * ((v - T.G m) / u)
        = (-(s / u)) * v + (T.P c m + s * T.G m / u) := fun v => by ring
    rw [key] at e1 e2 ⊢
    exact conv_piece (convex_line _ _) (Set.mem_univ _) (Set.mem_univ _) (max_le hz h1)
      (le_min hz' h1') e1 e2

/-! ### Computation -/

structure Pt where
  X : ℕ
  b : ℕ
  f : ℕ

/-- Binary search (its result is checked). -/
def loc (g : Array ℕ) (X : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | n + 1, lo, hi => if hi ≤ lo then lo else
    let mid := (lo + hi) / 2
    if g.getD mid 0 ≤ X then loc g X n (mid + 1) hi else loc g X n lo mid

def Tab.val (T : Tab) (c X b : ℕ) : ℕ :=
  if b = 0 then Power.upPow SC bitsT (T.G 0 * SC / X + 1) (T.P c 0)
  else if b = T.K then T.P c (T.K - 1)
  else
    let u := T.P c (b - 1)
    let g := T.G (b - 1)
    u - (u - T.P c b) * (X - g) / (T.G b - g)

def Tab.pt (T : Tab) (c X : ℕ) : Pt :=
  let b := loc T.g X 12 0 T.K
  ⟨X, b, T.val c X b⟩

def Tab.ptOk (T : Tab) (p : Pt) : Bool :=
  decide (0 < p.X ∧ p.b ≤ T.K) && (p.b == 0 || decide (T.G (p.b - 1) ≤ p.X))
  && (p.b == T.K || decide (p.X < T.G p.b))

theorem ptOk_loc (h : T.Ok) {p : Pt} (hp : T.ptOk p = true) : T.Loc p.b p.X ∧ 0 < p.X := by
  simp only [Tab.ptOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  exact ⟨h.loc h2 (h3.imp id fun h => by exact_mod_cast h) (h4.imp id fun h => by exact_mod_cast h), h1⟩

theorem floor_sub {u a b : ℕ} (h : a / b ≤ u) : ((u - a / b : ℕ) : ℝ) ≥ u - (a : ℝ) / b := by
  rw [Nat.cast_sub h]
  have : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
  linarith

theorem val_sound (h : T.Ok) (c : ℕ) {X b : ℕ} (hX : 0 < X) (hb : T.Loc b X) :
    T.W c X ≤ T.val c X b := by
  have hK := h.K2
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  unfold Tab.val
  split_ifs with h1 h2
  · subst h1
    rw [W_zero h c hX' (hb.2.2 0 (by omega) le_rfl).le]
    have hg : (0 : ℝ) < T.G 0 := by exact_mod_cast h.g0
    have hS : 0 < SC := by norm_num [SC]
    have hx : (T.G 0 : ℝ) / X ≤ ((T.G 0 * SC / X + 1 : ℕ) : ℝ) / SC := by
      rw [le_div_iff₀ SCpos]
      have : ((T.G 0 * SC : ℕ) : ℝ) / X < (T.G 0 * SC / X : ℕ) + 1 := by
        rw [div_lt_iff₀ hX']
        have := Nat.lt_mul_div_succ (T.G 0 * SC) hX
        rw [mul_comm X] at this
        exact_mod_cast this
      push_cast at this ⊢
      rw [div_mul_eq_mul_div]; exact this.le
    have := Power.upPow_sound hS bitsT (T.G 0 / X : ℝ) (T.P c 0 / SC : ℝ) _ (T.P c 0)
      (div_pos hg hX') hx (by positivity) le_rfl
    rw [bitsT_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right SCpos] at this
    exact this
  · subst h2
    rw [W_last h c (hb.2.1 _ (by omega))]
  · have hbK : b < T.K := lt_of_le_of_ne hb.1 h2
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have g1 := hb.2.1 m (by omega)
    have g2 := (hb.2.2 _ hbK le_rfl).le
    have hg := h.mono m hbK
    have hp := h.anti c m hbK
    rw [W_mid h c hbK g1 g2]
    simp only [Nat.add_sub_cancel]
    have g1' : T.G m ≤ X := by exact_mod_cast g1
    have g2' : X ≤ T.G (m + 1) := by exact_mod_cast g2
    have q1 : (T.P c m - T.P c (m + 1)) * (X - T.G m) / (T.G (m + 1) - T.G m) ≤ T.P c m := by
      refine Nat.div_le_of_le_mul ?_
      rw [mul_comm (T.G (m + 1) - T.G m)]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    refine le_trans (le_of_eq ?_) (floor_sub q1)
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub g1', Nat.cast_sub hg.le]
    ring

/-- Extra height that lifts the chord above the prices at interior knots `q, …, q + n - 1`. -/
def lift (T : Tab) (c : ℕ) (A B : Pt) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, q, acc =>
    let l := T.P c q * (B.X - A.X)
    let r := A.f * (B.X - T.G q) + B.f * (T.G q - A.X)
    lift T c A B n (q + 1) (if l ≤ r then acc else max acc ((l - r) / (B.X - A.X) + 1))

theorem lift_ge (c : ℕ) (A B : Pt) (n q acc : ℕ) : acc ≤ lift T c A B n q acc := by
  induction n generalizing q acc with
  | zero => exact le_rfl
  | succ n ih =>
    refine le_trans ?_ (ih _ _)
    split_ifs
    exacts [le_rfl, le_max_left _ _]

theorem lift_sound (c : ℕ) (A B : Pt) (n q acc : ℕ) (hAB : A.X < B.X) {i : ℕ} (h1 : q ≤ i)
    (h2 : i < q + n) : T.P c i * (B.X - A.X) ≤ A.f * (B.X - T.G i) + B.f * (T.G i - A.X)
      + lift T c A B n q acc * (B.X - A.X) := by
  induction n generalizing q acc with
  | zero => omega
  | succ n ih =>
    rcases h1.eq_or_lt with rfl | h1
    · set l := T.P c q * (B.X - A.X) with hl
      set r := A.f * (B.X - T.G q) + B.f * (T.G q - A.X) with hr
      have hd : 0 < B.X - A.X := by omega
      have g := lift_ge (T := T) c A B n (q + 1)
        (if l ≤ r then acc else max acc ((l - r) / (B.X - A.X) + 1))
      show l ≤ r + lift T c A B n (q + 1) _ * _
      refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ g) r)
      split_ifs with hlr
      · omega
      · have : (l - r) < (B.X - A.X) * ((l - r) / (B.X - A.X) + 1) := Nat.lt_mul_div_succ _ hd
        have h3 : ((l - r) / (B.X - A.X) + 1) * (B.X - A.X)
            ≤ max acc ((l - r) / (B.X - A.X) + 1) * (B.X - A.X) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
        rw [mul_comm] at this
        omega
    · exact ih (q + 1) _ h1 (by omega)

def Tab.lft (T : Tab) (c : ℕ) (A B : Pt) : ℕ := if B.b ≤ A.b then 0 else lift T c A B (B.b - A.b) A.b 0

/-- **Chord bound along a segment.** -/
theorem edge_sound (h : T.Ok) {c X Y bX bY : ℕ} (hA : T.ptOk ⟨X, bX, T.val c X bX⟩ = true)
    (hB : T.ptOk ⟨Y, bY, T.val c Y bY⟩ = true) (hXY : X ≤ Y) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    let l := T.lft c ⟨X, bX, T.val c X bX⟩ ⟨Y, bY, T.val c Y bY⟩
    T.W c ((1 - θ) * X + θ * Y) ≤ (1 - θ) * (T.val c X bX + l : ℕ) + θ * (T.val c Y bY + l : ℕ) := by
  intro l
  obtain ⟨la, xa⟩ := ptOk_loc h hA
  obtain ⟨lb, xb⟩ := ptOk_loc h hB
  simp only at la xa lb xb
  have v1 := val_sound h c xa la
  have v2 := val_sound h c xb lb
  set f := T.val c X bX
  set g := T.val c Y bY
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  push_cast
  rcases hXY.eq_or_lt with rfl | hlt
  · have hb : bX = bY := la.eq.symm.trans lb.eq
    have e : (1 - θ) * (X : ℝ) + θ * X = X := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left v1 (by linarith : 0 ≤ 1 - θ)
    have := mul_le_mul_of_nonneg_left v2 t0
    linarith
  have hlt' : (X : ℝ) < Y := by exact_mod_cast hlt
  have hd : (0 : ℝ) < Y - X := by linarith
  set α : ℝ := ((g : ℝ) - f) / (Y - X) with hα
  set β : ℝ := f + l - α * X with hβ
  have hαd : α * (Y - X) = g - f := div_mul_cancel₀ _ hd.ne'
  have := chord h c (x := X) (y := Y) (α := α) (β := β) (z := (1 - θ) * X + θ * Y)
    (by exact_mod_cast xa) (by rw [hβ]; linarith) (by rw [hβ]; linarith) (fun q hq h1 h2 => ?_)
    (by nlinarith) (by nlinarith)
  · refine this.trans (le_of_eq ?_)
    have : α * ((1 - θ) * X + θ * Y) + β = f + l + θ * (α * (Y - X)) := by rw [hβ]; ring
    rw [this, hαd]; ring
  · have q1 : bX ≤ q := by
      by_contra h3; exact absurd h1 (not_lt.2 (la.2.1 q (by omega)))
    have q2 : q < bY := by
      by_contra h3; exact absurd (lb.2.2 q hq (by omega)) (not_lt.2 h2.le)
    have h1' : X < T.G q := by exact_mod_cast h1
    have h2' : T.G q < Y := by exact_mod_cast h2
    have := lift_sound (T := T) c ⟨X, bX, f⟩ ⟨Y, bY, g⟩ (bY - bX) bX 0 hlt q1 (by omega)
    have hl : l = lift T c ⟨X, bX, f⟩ ⟨Y, bY, g⟩ (bY - bX) bX 0 := by
      show Tab.lft _ _ _ _ = _
      unfold Tab.lft; rw [ite_eq_right (by simp only; omega)]
    rw [← hl] at this
    simp only at this
    have : ((T.P c q * (Y - X) : ℕ) : ℝ) ≤ ((f * (Y - T.G q) + g * (T.G q - X) + l * (Y - X) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub hlt.le, Nat.cast_sub h1'.le, Nat.cast_sub h2'.le] at this
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) hd
    have : (α * T.G q + β) * (Y - X) = (f + l) * (Y - X) + (α * (Y - X)) * (T.G q - X) := by
      rw [hβ]; ring
    rw [this, hαd]; ring

end

end Rec
