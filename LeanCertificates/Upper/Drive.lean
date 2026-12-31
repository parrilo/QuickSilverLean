import LeanCertificates.Upper.Pair
import LeanCertificates.Upper.Work

/-!
# From checked models to the rate

`Good Λ T k D`: at every size, a law with label `k` and allowance `D` exists at the price `T.V k D`,
if laws for all smaller sizes do. `modelOk` checks one exported file. `rate_of_cover` turns a
cover of all labels and allowances by checked actions into the rate.
-/

open Finset GD
open scoped Gradient

namespace Rec

def Good (Λ : Labs) (T : Tab) (k : ℕ) (D : ℝ) : Prop :=
  ∀ S K : ℝ, 0 < S → 0 < K → Avail Λ T.V betaQ K aminQ sigQ S →
    ∃ L, Valid S D (Λ.T k) (Λ.C k) L ∧ ex L cnt ≤ K * S ^ (betaQ : ℝ) * T.V k D

theorem Works.good {Λ : Labs} {T : Tab} {Q : Link} {A : Act} {D : ℝ} (h : Works T Q A D)
    (hs : StepAt Λ T.V betaQ aminQ sigQ Q A) (h0 : 0 < D) (h1 : D < 1) : Good Λ T A.k D :=
  fun S K hS hK hav => hs S K D hS hK h0 h1 hav h.1 h.2

inductive Kind where
  | plain (E : End)
  | mix (E E' : End)
  | pair (P : PairM)

def Kind.ok (Λ : Labs) (Q : Link) : Kind → Bool
  | .plain E => plainOk Λ E Q
  | .mix E E' => mixOk Λ E E' Q
  | .pair P => pairOk Λ P Q

/-- An action, whether it is used below the first knot, and the knot ranges on which it is used. -/
structure Uses where
  A : Act
  low : Bool
  rs : List (ℕ × ℕ)

/-- The cover provided by one model: `(label, m0, m1)`; the part below the first knot is separate. -/
structure Cover where
  low : List ℕ
  rs : List (ℕ × ℕ × ℕ)
deriving DecidableEq

def coverOf (us : List Uses) : Cover :=
  ⟨(us.filter (·.low)).map (·.A.k), us.flatMap fun u => u.rs.map fun r => (u.A.k, r)⟩

def modelOk (Λ : Labs) (T : Tab) (M : Kind) (Q : Link) (us : List Uses) (cv : Cover) : Bool :=
  let tg := tgs T
  let Q := { Q with acts := us.map (·.A) }
  M.ok Λ Q && Q.sgn && decide (coverOf us = cv) && us.all fun u =>
    (!u.low || lowOk T tg Q u.A) &&
      let fx := fixedSum T (earlyF Q u.A)
      u.rs.all fun r => rangeOk T Q u.A fx r

/-- What a cover means. -/
def Cover.Holds (Λ : Labs) (T : Tab) (cv : Cover) : Prop :=
  (∀ k ∈ cv.low, ∀ D : ℝ, 0 < D → D * SC ≤ T.G 0 → Good Λ T k D) ∧
  ∀ r ∈ cv.rs, ∀ m, r.2.1 ≤ m → m < r.2.2 → ∀ D : ℝ, (T.G m : ℝ) ≤ D * SC → D * SC ≤ T.G (m + 1) →
    Good Λ T r.1 D

theorem model_sound {Λ : Labs} {T : Tab} (hT : T.Ok) {M : Kind} {Q : Link} {us : List Uses}
    {cv : Cover} (h : modelOk Λ T M Q us cv = true) : cv.Holds Λ T := by
  simp only [modelOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, rfl⟩, h4⟩ := h
  have st : ∀ u ∈ us, StepAt Λ T.V betaQ aminQ sigQ { Q with acts := us.map (·.A) } u.A := by
    intro u hu
    have hA : u.A ∈ us.map (·.A) := List.mem_map_of_mem hu
    cases M with
    | plain E => exact plain_step h1 hA (V_nonneg hT)
    | mix E E' => exact mix_step h1 hA (V_nonneg hT)
    | pair P => exact pair_step h1 hA (V_nonneg hT)
  have hS := SCpos
  have lt1 : ∀ {D : ℝ} {g : ℕ}, D * SC ≤ g → g < SC → D < 1 := fun {D g} h1 h2 => by
    have h2' : (g : ℝ) < SC := by exact_mod_cast h2
    exact lt_of_mul_lt_mul_right (a := (SC : ℝ)) (by rw [one_mul]; exact h1.trans_lt h2') hS.le
  constructor
  · intro k hk D d0 d1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hk
    obtain ⟨hu, ul⟩ := List.mem_filter.1 hu
    have hl := (h4 u hu).1.resolve_left (by rw [ul]; decide)
    have k3 : T.G 0 < SC := by
      simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1.2.2
    exact (low_sound hT h2 hl d0 d1).good (st u hu) d0 (lt1 d1 k3)
  · intro r hr m m0 m1 D d0 d1
    obtain ⟨u, hu, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    have ho := (h4 u hu).2 r hr'
    have k1 : r.2 < T.K ∧ T.G r.2 < SC := by
      simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1
    simp only at m0 m1
    have g0 : (0 : ℝ) < T.G m := by
      exact_mod_cast lt_of_lt_of_le hT.g0 (hT.le (Nat.zero_le _) (by omega))
    have g1 : T.G (m + 1) < SC := lt_of_le_of_lt (hT.le (by omega) k1.1) k1.2
    exact (range_sound hT h2 ho m0 m1 d0 d1).good (st u hu) (posr (g0.trans_le d0) hS) (lt1 d1 g1)

/-! ### The induction on sizes -/

theorem Valid.mono {S d d' t c : ℝ} {L : WLaw} (h : Valid S d t c L) (hd : d ≤ d') :
    Valid S d' t c L := by
  refine ⟨h.str, h.total, h.mean, fun m f xs H s y => (h.lab m f xs H s y).trans
    (ex_le h.str.nonneg fun e => ?_)⟩
  simp only [Rec.lab]
  have := mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg S) (sq_nonneg ‖(∇ f) (run (∇ f) s e.1)‖))
  linarith

/-- Test that the covers together contain every label and every interval. -/
def coverAll (NL K : ℕ) (cvs : List Cover) : Bool :=
  let low := cvs.flatMap (·.low)
  let rs := cvs.flatMap (·.rs)
  (List.range NL).all fun k => low.contains k &&
    let rk := rs.filter (·.1 == k)
    (List.range (K - 1)).all fun m => rk.any fun r => decide (r.2.1 ≤ m ∧ m < r.2.2)

theorem rate_of_cover {Λ : Labs} {T : Tab} (hΛ : Λ.ok = true) (hT : T.Ok) {cvs : List Cover}
    (hc : ∀ cv ∈ cvs, cv.Holds Λ T) (hall : coverAll Λ.t.size T.K cvs = true) (hNL : 0 < Λ.t.size)
    (hlow : ∀ k < Λ.t.size, SC ≤ 2 * T.P k (T.K - 1)) : RandomizedGDRate (68469 / 50000) := by
  have hS := SCpos
  have hK2 := hT.K2
  simp only [coverAll, List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hall
  have gl : (0 : ℝ) < T.G (T.K - 1) := by
    exact_mod_cast lt_of_lt_of_le hT.g0 (hT.le (Nat.zero_le _) (by omega))
  -- all allowances up to the last knot
  have good : ∀ k < Λ.t.size, ∀ D : ℝ, 0 < D → D * SC ≤ T.G (T.K - 1) → Good Λ T k D := by
    intro k hk D d0 d1
    obtain ⟨a1, a2⟩ := hall k hk
    have mid : ∀ m, m + 1 < T.K → (T.G m : ℝ) ≤ D * SC → D * SC ≤ T.G (m + 1) → Good Λ T k D := by
      intro m hm e0 e1
      obtain ⟨r, hr, r1⟩ := a2 m (by omega)
      obtain ⟨hr, hk'⟩ := List.mem_filter.1 hr
      obtain ⟨cv, hcv, hr⟩ := List.mem_flatMap.1 hr
      have := (hc cv hcv).2 r hr m r1.1 r1.2 D e0 e1
      rwa [beq_iff_eq.1 hk'] at this
    rcases pieces hT (D * SC) with h | h | ⟨m, hm, e0, e1⟩
    · have : k ∈ cvs.flatMap (·.low) := by simpa using a1
      obtain ⟨cv, hcv, hr⟩ := List.mem_flatMap.1 this
      exact (hc cv hcv).1 k hr D d0 h
    · have e : T.K - 2 + 1 = T.K - 1 := by omega
      refine mid (T.K - 2) (by omega) (le_trans ?_ h) (by rw [e]; exact d1)
      exact_mod_cast hT.le (by omega) (by omega)
    · exact mid m hm e0 e1
  have Vlow : ∀ k < Λ.t.size, ∀ d : ℝ, 0 < d → 1 / 2 ≤ T.V k d := by
    intro k hk d hd
    have a := W_anti hT k (mul_pos hd hS) (le_max_left (d * SC) (T.G (T.K - 1) : ℝ))
    rw [W_last hT k (le_max_right _ _)] at a
    have b : (SC : ℝ) ≤ 2 * T.P k (T.K - 1) := by exact_mod_cast hlow k hk
    rw [Tab.V, le_div_iff₀ hS]; linarith
  set M : ℝ := 10 ^ 7 with hM
  set K : ℝ := 2 * (M + 1) with hK
  have K0 : 0 < K := by positivity
  have bpos : (0 : ℝ) ≤ (betaQ : ℝ) := by norm_num [betaQ]
  have main : ∀ S : ℝ, 1 ≤ S → ∀ k < Λ.t.size, ∀ d : ℝ, 0 < d →
      ∃ L, Valid S d (Λ.T k) (Λ.C k) L ∧ ex L cnt ≤ K * S ^ (betaQ : ℝ) * T.V k d := by
    refine size_induction (M := M) (σ := sigQ) (by positivity) (by norm_num [sigQ])
      (by norm_num [sigQ]) ?_ ?_
    · intro S h1 h2 k hk d hd
      have lp := Labs.nonneg hΛ hk
      refine ⟨leaf S, leaf_valid (by linarith) hd.le lp.1 lp.2, (leaf_cnt (by linarith)).trans ?_⟩
      have p1 : 1 ≤ S ^ (betaQ : ℝ) := Real.one_le_rpow h1 bpos
      have p2 : (M + 1) * 1 ≤ (M + 1) * S ^ (betaQ : ℝ) :=
        mul_le_mul_of_nonneg_left p1 (by positivity)
      have p3 := mul_le_mul_of_nonneg_left (Vlow k hk d hd)
        (by positivity : 0 ≤ K * S ^ (betaQ : ℝ))
      rw [hK] at p3 ⊢
      linarith
    · intro S h1 ih k hk d hd
      have S0 : 0 < S := lt_of_lt_of_le (by positivity) h1
      have hav : Avail Λ T.V betaQ K aminQ sigQ S := by
        intro j hj a e a0 a1 he
        have q : (aminQ : ℝ) * M = 1 := by norm_num [aminQ, hM]
        have ap : (0 : ℝ) < aminQ := by norm_num [aminQ]
        exact ih (a * S) (by rw [← q]; exact mul_le_mul a0 h1 (by positivity) (ap.le.trans a0))
          (mul_le_mul_of_nonneg_right a1 S0.le) j hj e he
      rcases le_total (d * SC) (T.G (T.K - 1)) with h | h
      · exact good k hk d hd h S K S0 K0 hav
      · set d' : ℝ := T.G (T.K - 1) / SC with hd'
        have e1 : d' * SC = T.G (T.K - 1) := div_mul_cancel₀ _ hS.ne'
        obtain ⟨L, L1, L2⟩ := good k hk d' (by positivity) e1.le S K S0 K0 hav
        refine ⟨L, L1.mono ((div_le_iff₀ hS).2 h), L2.trans (le_of_eq ?_)⟩
        rw [Tab.V, Tab.V, W_last hT k h, W_last hT k e1.ge]
  have Λ0 : (Λ.T 0 : ℚ) = 0 ∧ (Λ.C 0 : ℚ) = 0 := by
    simp only [Labs.ok, Bool.and_eq_true, decide_eq_true_eq] at hΛ; exact hΛ.1
  have V0 := V_nonneg hT 0 (1 / 2)
  refine rate_of_gap (K := K * T.V 0 (1 / 2) + 10) (Q := 1) (by positivity) (by norm_num)
    fun S hS1 => ?_
  obtain ⟨L, L1, L2⟩ := main S hS1 0 hNL (1 / 2) (by norm_num)
  have hb : (1 : ℝ) / (68469 / 50000) = (betaQ : ℝ) := by norm_num [betaQ]
  rw [hb]
  refine L1.gapLaw (by norm_num) (by rw [Λ0.1]; norm_num) (by rw [Λ0.2]; norm_num) (L2.trans ?_)
  have p1 : 1 ≤ S ^ (betaQ : ℝ) := Real.one_le_rpow hS1 bpos
  linarith

/-! ### Reading a file -/

def pairsOf : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: pairsOf l
  | _ => []

def catN (l : List (Array ℕ)) : Array ℕ := l.foldl (· ++ ·) #[]

/-- Upper bounds for (expected visits) x (relative size)^β. -/
def wts (n : ℕ) (w a : ℕ → ℚ) (c s R : ℚ) : List ℚ :=
  (List.range n).map fun i => mkRat ((c * w i * upB (s * a i) / (1 - R)) * 10 ^ 30).ceil (10 ^ 30)

def linkOf (base : Bool) (E : End) (R : Raw) : Link :=
  let G := E.G
  let r := rsum G.n G.r
  ⟨base, R.d, R.u, (wts G.n G.w G.a 1 1 r).toArray, R.v, (wts G.n G.q G.b 1 1 r).toArray, []⟩

def usesOf (np : Bool) : ℕ → List String → List Uses
  | 0, _ => []
  | n + 1, l =>
    let A := l.toArray
    let g := fun i => A.getD i ""
    let k := (nats (g 0)).getD 0 0
    let lam := rats (g 1)
    if np then
      let u := nats (g 4)
      ⟨⟨k, lam, nats (g 2), nats (g 3)⟩, u.getD 0 0 == 1, pairsOf (u.toList.drop 1)⟩
        :: usesOf np n (l.drop 5)
    else
      let st := nats (g 2)
      let u := nats (g 7)
      ⟨⟨k, lam, catN [Array.replicate st.size 0, st, nats (g 3), nats (g 5)],
        catN [nats (g 4), nats (g 6)]⟩, u.getD 0 0 == 1, pairsOf (u.toList.drop 1)⟩
        :: usesOf np n (l.drop 8)

def buildFile (s : String) : Kind × Link × List Uses :=
  let l := s.splitOn "\n"
  let kind := l.headD ""
  let na := (nats ((l.drop 1).headD "")).getD 0 0
  let tr := fun i => readRaw ((l.drop (2 + 22 * i)).take 22)
  if kind = "plain" then
    let R := tr 0
    let E := mkEnd R .plain
    (.plain E, linkOf false E R, usesOf true na (l.drop 24))
  else if kind = "mix" then
    let R := tr 0
    let R' := tr 1
    let E := mkEnd R .zero
    (.mix E (mkEnd R' (.top R.e)), linkOf true E R', usesOf true na (l.drop 46))
  else
    let RH := tr 0
    let RL := tr 1
    let RR := tr 2
    let EL := mkEnd RL .plain
    let ER := mkEnd RR .plain
    let s := EL.G.a 0
    let y1 := ER.G.a 0 / s
    let l0 := EL.m.γ 0 / s ^ 2
    let l1 := ER.m.γ 0 / s ^ 2
    let n := RH.n
    let EH := mkEnd RH (.head (tab n fun i => (1 - RH.mix.at i) + RH.mix.at i * y1)
      (tab n fun i => (1 - RH.mix.at i) * l0 + RH.mix.at i * l1))
    let P : PairM := ⟨EH, EL, ER, RH.mix⟩
    let d := RL.d
    let R := P.R0
    let hu := (List.range n).map fun i => RH.d * RH.u.at i / d
    let hv := (List.range n).map fun i => RH.d * RH.v.at i / d
    let z : List ℚ → List ℚ := fun l => 0 :: l.drop 1
    let o : List ℚ → List ℚ := fun l => 1 :: l.drop 1
    let Q : Link := ⟨false, d, (hu ++ hv ++ o RL.u.toList ++ o RR.u.toList).toArray,
      (wts n EH.G.w EH.G.a 1 s R ++ wts n EH.G.q EH.G.b 1 s R
        ++ z (wts RL.n EL.G.w EL.G.a P.p0 1 R) ++ z (wts RR.n ER.G.w ER.G.a P.p1 1 R)).toArray,
      RL.v ++ RR.v,
      (wts RL.n EL.G.q EL.G.b P.p0 1 R ++ wts RR.n ER.G.q ER.G.b P.p1 1 R).toArray, []⟩
    (.pair P, Q, usesOf false na (l.drop 68))

def fileOk (Λ : Labs) (T : Tab) (s : String) (cv : Cover) : Bool :=
  let b := buildFile s
  modelOk Λ T b.1 b.2.1 b.2.2 cv

theorem file_sound {Λ : Labs} {T : Tab} (hT : T.Ok) {s : String} {cv : Cover}
    (h : fileOk Λ T s cv = true) : cv.Holds Λ T := model_sound hT h

/-- Line 0: labels `t`, line 1: labels `c`, line 2: knots, then one line of prices per label. -/
def readLabs (s : String) : Labs :=
  let l := s.splitOn "\n"
  ⟨rats (l.headD ""), rats ((l.drop 1).headD "")⟩
def readTab (s : String) : Tab :=
  let l := (s.splitOn "\n").filter (· ≠ "")
  ⟨nats ((l.drop 2).headD ""), ((l.drop 3).map nats).toArray⟩

end Rec
