import LeanCertificates.Upper.Poly

/-!
# The certificate check

`certOk` is a computation with rational numbers; `cert_of_ok` turns its success into a `Cert`
for every dimension.
-/

open scoped RealInnerProductSpace
open Finset Sparse

namespace Rec

/-! ### Changing coordinates -/

abbrev Sub := Atom → List (ℚ × ℕ)

def sub1 (σ : Sub) (X : Lin) : List (ℚ × ℕ) :=
  X.flatMap fun p => (σ p.2).map fun q => (p.1 * q.1, q.2)

def key2 (K a b : ℕ) : ℕ := if a ≤ b then a * K + b else b * K + a

def expand (K : ℕ) (σ : Sub) (T : List Term) : List (ℕ × ℚ) :=
  T.flatMap fun t => if t.1 = 0 then [] else
    let Y := sub1 σ t.2.2
    (sub1 σ t.2.1).flatMap fun p => Y.map fun q => (key2 K p.2 q.2, t.1 * p.1 * q.1)

def atomOk (n : ℕ) : Atom → Bool
  | .z i => decide (i < n)
  | .g i => decide (i < n)
  | .y => true

def termsOk (n : ℕ) (T : List Term) : Bool :=
  T.all fun t => t.2.1.all (fun p => atomOk n p.2) && t.2.2.all fun p => atomOk n p.2

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def lc (U : ℕ → V) (X : List (ℚ × ℕ)) : V := (X.map fun p => (p.1 : ℝ) • U p.2).sum

theorem lc_append (U : ℕ → V) (X Y) : lc U (X ++ Y) = lc U X + lc U Y := by simp [lc]

theorem lc_scale (U : ℕ → V) (c : ℚ) (X) :
    lc U (X.map fun q => (c * q.1, q.2)) = (c : ℝ) • lc U X := by
  induction X with
  | nil => simp [lc]
  | cons p X ih =>
    simp only [lc, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih]; push_cast; rw [mul_smul]

theorem lc_sub1 {n : ℕ} {σ : Sub} {U : ℕ → V} {v : Atom → V}
    (h : ∀ a, atomOk n a = true → lc U (σ a) = v a) {X : Lin}
    (hX : X.all (fun p => atomOk n p.2) = true) : lc U (sub1 σ X) = val v X := by
  induction X with
  | nil => rfl
  | cons p X ih =>
    rw [List.all_cons, Bool.and_eq_true] at hX
    have e : sub1 σ (p :: X) = (σ p.2).map (fun q => (p.1 * q.1, q.2)) ++ sub1 σ X := rfl
    rw [e, lc_append, lc_scale, h _ hX.1, ih hX.2, val_cons]

/-- Vector values of a quadratic polynomial. -/
noncomputable def evV (K : ℕ) (U : ℕ → V) (L : List (ℕ × ℚ)) : ℝ :=
  (L.map fun p => (p.2 : ℝ) * ⟪U (p.1 / K), U (p.1 % K)⟫).sum

theorem evV_append (K) (U : ℕ → V) (L M) : evV K U (L ++ M) = evV K U L + evV K U M := by
  simp [evV]

theorem key2_val {K a b : ℕ} (ha : a < K) (hb : b < K) (U : ℕ → V) :
    ⟪U (key2 K a b / K), U (key2 K a b % K)⟫ = ⟪U a, U b⟫ := by
  have hK : 0 < K := by omega
  unfold key2
  split_ifs
  · rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
      add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt ha, Nat.mul_add_mod, Nat.mod_eq_of_lt ha,
      add_zero, real_inner_comm]

theorem evV_products {K : ℕ} (U : ℕ → V) (c : ℚ) (X Y : List (ℚ × ℕ)) (hX : ∀ p ∈ X, p.2 < K)
    (hY : ∀ p ∈ Y, p.2 < K) :
    evV K U (X.flatMap fun p => Y.map fun q => (key2 K p.2 q.2, c * p.1 * q.1))
      = (c : ℝ) * ⟪lc U X, lc U Y⟫ := by
  induction X with
  | nil => simp [evV, lc]
  | cons p X ih =>
    have h1 : evV K U (Y.map fun q => (key2 K p.2 q.2, c * p.1 * q.1))
        = (c : ℝ) * ((p.1 : ℝ) * ⟪U p.2, lc U Y⟫) := by
      clear ih
      induction Y with
      | nil => simp [evV, lc]
      | cons q Y ih =>
        have := ih fun q hq => hY q (by simp [hq])
        simp only [evV, List.map_cons, List.sum_cons, lc] at this ⊢
        rw [this, key2_val (hX p (by simp)) (hY q (by simp)), inner_add_right, inner_smul_right]
        push_cast; ring
    rw [List.flatMap_cons, evV_append, h1, ih fun p hp => hX p (by simp [hp])]
    simp only [lc, List.map_cons, List.sum_cons, inner_add_left, inner_smul_left, conj_trivial]
    ring

theorem mem_sub1 {n K : ℕ} {σ : Sub} (hK : ∀ a, atomOk n a = true → ∀ p ∈ σ a, p.2 < K) {X : Lin}
    (hX : X.all (fun p => atomOk n p.2) = true) : ∀ p ∈ sub1 σ X, p.2 < K := by
  intro p hp
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hK _ (List.all_eq_true.1 hX a ha) q hq

theorem expand_val {n K : ℕ} {σ : Sub} {U : ℕ → V} {v : Atom → V}
    (h : ∀ a, atomOk n a = true → lc U (σ a) = v a)
    (hK : ∀ a, atomOk n a = true → ∀ p ∈ σ a, p.2 < K) {T : List Term}
    (hT : termsOk n T = true) : evV K U (expand K σ T) = tvs v T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [termsOk, List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at hT
    obtain ⟨⟨h1, h2⟩, h3⟩ := hT
    have ih := ih h3
    rw [expand] at ih
    rw [expand, List.flatMap_cons, evV_append, ih]
    have e : tvs v (t :: T) = tv v t + tvs v T := by simp [tvs]
    rw [e]
    congr 1
    split_ifs with h0
    · simp [evV, tv, h0]
    · rw [evV_products U _ _ _ (mem_sub1 hK h1) (mem_sub1 hK h2), lc_sub1 h h1, lc_sub1 h h2, tv]

theorem isQuad_tvs (T : List Term) : IsQuad fun v : Atom → V => tvs v T := by
  refine IsQuad.sum fun t _ => ?_
  have h : ∀ X : Lin, ∃ F : (Atom → V) →ₗ[ℝ] V, ∀ v, F v = val v X := by
    intro X
    induction X with
    | nil => exact ⟨0, fun v => by simp⟩
    | cons p X ih =>
      obtain ⟨F, hF⟩ := ih
      exact ⟨(p.1 : ℝ) • LinearMap.proj p.2 + F, fun v => by simp [hF]⟩
  obtain ⟨F, hF⟩ := h t.2.1
  obtain ⟨F', hF'⟩ := h t.2.2
  have := ((isQuad_inner (V := V) false true).comp
    (LinearMap.pi fun b : Bool => if b then F' else F)).mul (t.1 : ℝ)
  have e : (fun v : Atom → V => tv v t) = fun v => (t.1 : ℝ)
      * ⟪(LinearMap.pi fun b : Bool => if b then F' else F) v false,
        (LinearMap.pi fun b : Bool => if b then F' else F) v true⟫ := by
    funext v; simp [tv, hF, hF']
  rw [e]; exact this

end

/-- Coordinates. -/
theorem evV_coord {d K : ℕ} (U : ℕ → Eu d) (L : List (ℕ × ℚ)) :
    evV K U L = ∑ i, ev (mono K fun a => U a i) L := by
  induction L with
  | nil => simp [evV]
  | cons p L ih =>
    have e : evV K U (p :: L) = (p.2 : ℝ) * ⟪U (p.1 / K), U (p.1 % K)⟫ + evV K U L := by simp [evV]
    rw [e, ih]
    simp only [ev_cons, sum_add_distrib, ← mul_sum, mono, PiLp.inner_apply]
    congr 2
    exact sum_congr rfl fun i _ => by simp [mul_comm]

/-! ### The two coordinate systems -/

/-- Positions divided by `x`, and `y` shifted by `s` times the last scaled position. -/
def scaled (n : ℕ) (x : ℕ → ℚ) (s : ℚ) : Sub
  | .z i => [(x i, i)]
  | .g i => [(1, n + i)]
  | .y => [(1, 2 * n), (-s, n - 1)]

/-- Positions relative to `y`. -/
def rela (n : ℕ) : Sub
  | .z i => [(1, i), (1, 2 * n)]
  | .g i => [(1, n + i)]
  | .y => [(1, 2 * n)]

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def scaledU (n : ℕ) (x : ℕ → ℚ) (s : ℚ) (v : Atom → V) (a : ℕ) : V :=
  if a < n then ((x a : ℝ)⁻¹) • v (.z a) else if a < 2 * n then v (.g (a - n))
  else if a = 2 * n then v .y + ((s : ℝ) * (x (n - 1) : ℝ)⁻¹) • v (.z (n - 1)) else 0

noncomputable def relaU (n : ℕ) (v : Atom → V) (a : ℕ) : V :=
  if a < n then v (.z a) - v .y else if a < 2 * n then v (.g (a - n))
  else if a = 2 * n then v .y else 0

theorem scaled_ok {n : ℕ} (hn : 0 < n) {x : ℕ → ℚ} (hx : ∀ i < n, x i ≠ 0) (s : ℚ) (v : Atom → V)
    (a : Atom) (ha : atomOk n a = true) : lc (scaledU n x s v) (scaled n x s a) = v a := by
  match a with
  | .z i =>
    have hi : i < n := by simpa [atomOk] using ha
    have : (x i : ℝ) ≠ 0 := by exact_mod_cast hx i hi
    simp [lc, scaled, scaledU, hi, smul_smul, this]
  | .g i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp [lc, scaled, scaledU, show n + i < 2 * n by omega]
  | .y =>
    have h : n - 1 < n := by omega
    simp only [lc, scaled, scaledU, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h,
      ite_true, show ¬ 2 * n < n by omega, ite_false, lt_irrefl, smul_smul]
    push_cast; module

theorem rela_ok {n : ℕ} (v : Atom → V) (a : Atom) (ha : atomOk n a = true) :
    lc (relaU n v) (rela n a) = v a := by
  match a with
  | .z i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp [lc, rela, relaU, hi, show ¬ 2 * n < n by omega]
  | .g i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp [lc, rela, relaU, show n + i < 2 * n by omega]
  | .y => simp [lc, rela, relaU, show ¬ 2 * n < n by omega]

end

theorem scaled_lt {n : ℕ} (hn : 0 < n) (x : ℕ → ℚ) (s : ℚ) (a : Atom) (ha : atomOk n a = true) :
    ∀ p ∈ scaled n x s a, p.2 < 2 * n + 1 := by
  match a with
  | .z i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp only [scaled, List.mem_singleton]; rintro p rfl; simp only; omega
  | .g i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp only [scaled, List.mem_singleton]; rintro p rfl; simp only; omega
  | .y =>
    simp only [scaled, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> simp only <;> omega

theorem rela_lt {n : ℕ} (a : Atom) (ha : atomOk n a = true) :
    ∀ p ∈ rela n a, p.2 < 2 * n + 1 := by
  match a with
  | .z i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp only [rela, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> simp only <;> omega
  | .g i =>
    have hi : i < n := by simpa [atomOk] using ha
    simp only [rela, List.mem_singleton]; rintro p rfl; simp only; omega
  | .y => simp only [rela, List.mem_singleton]; rintro p rfl; simp only; omega

/-! ### Variance payments -/

/-- Descendants of `k` other than `k`, latest first. -/
def subtree (n : ℕ) (par : ℕ → ℕ) (k : ℕ) : List ℕ :=
  ((List.range' (k + 1) (n - k - 1)).foldl
    (fun (s : Array Bool × List ℕ) j =>
      if s.1.getD (par j) false then (s.1.setIfInBounds j true, j :: s.2) else s)
    ((Array.replicate n false).setIfInBounds k true, [])).2

def subOrd (n : ℕ) (par : ℕ → ℕ) (k : ℕ) : Array ℕ :=
  ((subtree n par k).flatMap (fun j => [n + j, j]) ++ [n + k, 2 * n, k]).toArray

def act (n : ℕ) (P : Array ℕ) (z j : ℕ) : Bool :=
  decide (P.getD j 0 ≠ z ∧ P.getD (n + j) 0 ≠ z)

/-- `κ` is at most the minimum of the graph form with `z_k - y` fixed, everything outside the
subtree of `k` at rest, and `y` free. -/
def payOk (n : ℕ) (par : ℕ → ℕ) (A : Array Row) (U : ℕ) (κ : ℚ) (k : ℕ) : Bool :=
  let ord := subOrd n par k
  let P := posOf (2 * n + 1) ord
  posOk (2 * n + 1) ord P && act n P ord.size k
    && (List.range' 1 (n - 1)).all (fun j => !act n P ord.size (par j) || act n P ord.size j)
    && decide (0 < ord.size ∧ ord.getD (ord.size - 1) 0 = k)
    && match pinned (2 * n + 1) A ord P with
      | none => false
      | some c => decide (κ * U ≤ c)

/-- Whether `j` is a descendant of `i`. -/
def anc (par : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, j => if j ≤ i then decide (j = i) else if par j < j then anc par i f (par j) else false

theorem anc_of_desc {par : ℕ → ℕ} {i j : ℕ} (h : Desc par i j) : ∀ f, j < f → anc par i f j = true := by
  induction h with
  | refl => intro f hf; cases f <;> simp [anc]
  | @step j hp hd ih =>
    intro f hf
    match f with
    | f + 1 =>
      have := hd.le
      rw [anc, ite_eq_right (by omega), ite_eq_left hp]
      exact ih f (by omega)

def bitsP : ℕ := 2 ^ 120
def bitsK : ℕ := 2 ^ 144

/-- The whole check of one certificate. -/
def certOk (G : GQ) (m : MQ) (x : ℕ → ℚ) (s : ℚ) (ord : Array ℕ) (κ : ℕ → ℚ) : Bool :=
  let n := G.n
  let K := 2 * n + 1
  let T := terms G m
  boundsOk G m && vanish (keys G m) && termsOk n T
    && (List.range n).all (fun i => decide (x i ≠ 0))
    && psd K K bitsP ord (expand K (scaled n x s) T)
    && m.U.all (fun c => decide (0 ≤ c.2.2 ∧ 1 ≤ c.1) && !anc G.par c.1 (c.2.1 + 1) c.2.1)
    && m.C.all (fun c => decide (0 ≤ c.2.2))
    && (List.range n).all (fun i => decide (0 ≤ m.ν i ∧ 0 ≤ m.Cm i ∧ 0 ≤ m.η i ∧ 0 ≤ m.u i ∧ 0 ≤ m.pi i))
    && let L := expand K (rela n) T
       let E := graph K K bitsK L
       let A := adjacency K E
       E.all (fun e => decide (e.1 ≠ e.2.1))
       && (List.range' 1 (n - 1)).all fun k => decide (κ k ≤ 0) || payOk n G.par A bitsK (κ k) k

theorem cert_of_ok {G : GQ} {m : MQ} {x : ℕ → ℚ} {s : ℚ} {ord : Array ℕ} {κ : ℕ → ℚ}
    (h : certOk G m x s ord κ = true) (d : ℕ) :
    Cert (Eu d) G.geo m.mult (fun v => tvs v (terms G m)) fun k => κ k := by
  simp only [certOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9, h10⟩ := h
  have hb := h1
  simp only [boundsOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hn : 0 < G.n := hb.1.1.1
  have hUb := List.all_eq_true.1 hb.1.2
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h4 h8
  have rc : ∀ {q : ℚ}, 0 ≤ q → (0 : ℝ) ≤ (q : ℝ) := fun h => Rat.cast_nonneg.2 h
  have psd0 : ∀ v : Atom → Eu d, 0 ≤ tvs v (terms G m) := by
    intro v
    rw [← expand_val (scaled_ok hn h4 s v) (scaled_lt hn x s) h3, evV_coord]
    refine sum_nonneg fun i _ => psd_sound h5 _ fun a ha => ?_
    simp [scaledU, show ¬ a < G.n by omega, show ¬ a < 2 * G.n by omega,
      show ¬ a = 2 * G.n by omega]
  have hUm : ∀ c ∈ m.mult.U, ∃ c' ∈ m.U, c = (c'.1, c'.2.1, (c'.2.2 : ℝ)) := fun c hc => by
    obtain ⟨c', h, e⟩ := List.mem_map.1 hc; exact ⟨c', h, e.symm⟩
  refine ⟨fun e f fy fm v => ?_, isQuad_tvs _, psd0, fun k k1 k2 v hv => ?_, fun c hc => ?_,
    fun k _ k2 => ?_, fun c hc => ?_, fun k k2 => ?_, fun k k2 => ?_, fun k _ k2 => ?_,
    fun k _ k2 => ?_⟩
  · rw [← total_val G m e f fy fm v h1, vanish_sound h2, add_zero]
  · rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h10 k (by
      rw [List.mem_range'_1]; have : k < G.n := k2; omega)) with h | h
    · have h' : (κ k : ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true h
      exact (mul_nonpos_of_nonpos_of_nonneg h' (sq_nonneg _)).trans (psd0 v)
    · simp only [payOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4, p5⟩, p6⟩ := h
      split at p6
      · simp at p6
      next c hc =>
      have p6 := of_decide_eq_true p6
      set oo := subOrd G.n G.par k
      set P := posOf (2 * G.n + 1) oo
      have act_desc : ∀ j, Desc G.par k j → j < G.n → act G.n P oo.size j = true := by
        intro j hd
        induction hd with
        | refl => intro _; exact p2
        | @step j hp _ ih =>
          intro hj
          have := List.all_eq_true.1 p3 j (by rw [List.mem_range'_1]; omega)
          rw [ih (by omega)] at this
          simpa using this
      have hu : ∀ i a, (a < 2 * G.n + 1 → P.getD a 0 = oo.size) → relaU G.n v a i = 0 := by
        intro i a ha
        unfold relaU
        by_cases c1 : a < G.n
        · have hnd : ¬ Desc G.par k a := fun hd => by
            have := of_decide_eq_true (act_desc a hd c1)
            exact this.1 (ha (by omega))
          rw [ite_eq_left c1, (hv a c1 hnd).1]; simp
        by_cases c2 : a < 2 * G.n
        · have hnd : ¬ Desc G.par k (a - G.n) := fun hd => by
            have := of_decide_eq_true (act_desc (a - G.n) hd (by omega))
            rw [Nat.add_sub_cancel' (by omega)] at this
            exact this.2 (ha (by omega))
          rw [ite_eq_right c1, ite_eq_left c2, (hv (a - G.n) (show a - G.n < G.n by omega) hnd).2]; simp
        by_cases c3 : a = 2 * G.n
        · -- the center is listed
          exfalso
          have hm : ∃ i < oo.size, oo.getD i 0 = 2 * G.n := by
            have : 2 * G.n ∈ oo := by simp [oo, subOrd]
            obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.1 this
            exact ⟨i, hi, by simp [Array.getD, hi, e]⟩
          obtain ⟨i, hi, e⟩ := hm
          have q := p1
          simp only [posOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
            decide_eq_true_eq] at q
          have q1 := (q.1 i hi).2
          rw [e, ← c3, ha (by omega)] at q1
          omega
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]; simp
      have key := fun i => pinned_sound (K := 2 * G.n + 1) (by norm_num [bitsK] : 0 < bitsK) p1 p4 h9
        hc (fun a => relaU G.n v a i) (hu i)
      rw [p5] at key
      have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
      rw [← mul_sum, ← mul_sum, ← evV_coord, expand_val (rela_ok v) rela_lt h3] at hsum
      have hk : relaU G.n v k = v (.z k) - v .y := ite_eq_left k2
      rw [hk] at hsum
      have en : ∑ i, (v (.z k) - v .y) i ^ 2 = ‖v (.z k) - v .y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [en] at hsum
      have hB : (0 : ℝ) < bitsK := by norm_num [bitsK]
      have p6' : (κ k : ℝ) * bitsK ≤ c := by exact_mod_cast p6
      refine le_of_mul_le_mul_left ?_ hB
      refine le_trans ?_ hsum
      have := mul_le_mul_of_nonneg_right p6' (sq_nonneg ‖v (.z k) - v .y‖)
      linarith
  · obtain ⟨c', hc', rfl⟩ := hUm c hc
    have a := List.all_eq_true.1 h6 c' hc'
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at a
    have b := of_decide_eq_true (hUb c' hc')
    refine ⟨rc a.1.1, a.1.2, b.1, b.2, fun hd => ?_⟩
    have t : anc G.par c'.1 (c'.2.1 + 1) c'.2.1 = true := anc_of_desc hd _ (Nat.lt_succ_self _)
    rw [a.2] at t; simp at t
  · exact rc (h8 k k2).1
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact rc (of_decide_eq_true (List.all_eq_true.1 h7 c' hc'))
  · exact rc (h8 k k2).2.1
  · exact rc (h8 k k2).2.2.1
  · exact rc (h8 k k2).2.2.2.1
  · exact rc (h8 k k2).2.2.2.2

end Rec
