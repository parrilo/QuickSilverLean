import LeanCertificates.Upper.Read
import LeanCertificates.Upper.Move
import LeanCertificates.Power

/-!
# One model with all its actions

A `Link` is the part of a model that the work inequality uses: for every child an allowance ratio
and an upper bound `W` for (expected visits) x (relative size)^β, and for every action the labels.
`plainOk`, `mixOk` and `pairOk` check a model against its link. The conclusion is `StepAt`:
if the children have laws with prices `V` and the work inequality holds, so does the parent.
-/

open Finset GD

namespace Rec

/-- Labels `(t, c)`; there are `NL` of them. -/
structure Labs where
  t : Array ℚ
  c : Array ℚ

def Labs.T (Λ : Labs) (k : ℕ) : ℚ := Λ.t.getD k 0
def Labs.C (Λ : Labs) (k : ℕ) : ℚ := Λ.c.getD k 0

def Labs.ok (Λ : Labs) : Bool :=
  decide (Λ.T 0 = 0 ∧ Λ.C 0 = 0) && (List.range Λ.t.size).all fun k =>
    decide (0 ≤ Λ.T k ∧ 0 ≤ Λ.C k)

theorem Labs.nonneg {Λ : Labs} (h : Λ.ok = true) {k : ℕ} (hk : k < Λ.t.size) :
    (0 : ℝ) ≤ Λ.T k ∧ (0 : ℝ) ≤ Λ.C k := by
  simp only [Labs.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨rc0 (h.2 k hk).1, rc0 (h.2 k hk).2⟩

structure Act where
  k : ℕ
  lam : Array ℚ
  E : Array ℕ
  L : Array ℕ

def Act.e (A : Act) (i : ℕ) : ℕ := A.E.getD i 0
def Act.l (A : Act) (i : ℕ) : ℕ := A.L.getD i 0

structure Link where
  base : Bool
  d : ℚ
  u : Array ℚ
  WE : Array ℚ
  v : Array ℚ
  WL : Array ℚ
  acts : List Act

def Link.U (K : Link) (i : ℕ) : ℚ := K.u.getD i 0
def Link.V (K : Link) (i : ℕ) : ℚ := K.v.getD i 0
def Link.We (K : Link) (i : ℕ) : ℚ := K.WE.getD i 0
def Link.Wl (K : Link) (i : ℕ) : ℚ := K.WL.getD i 0

/-- The allowance used by the certificate when the parent has allowance `D`. -/
noncomputable def Link.cap (K : Link) (D : ℝ) : ℝ := if K.base then min D K.d else K.d

/-- Allowance of a last child. -/
noncomputable def lastD (a D v : ℝ) : ℝ := 1 - (1 - D) * ((1 - a * v) / (1 - a))

/-- Expected price of the children. -/
noncomputable def load (V : ℕ → ℝ → ℝ) (K : Link) (A : Act) (D : ℝ) : ℝ :=
  (∑ i ∈ range K.u.size, (K.We i : ℝ) * V (A.e i) (K.cap D * K.U i))
  + ∑ i ∈ range K.v.size, (K.Wl i : ℝ) * V (A.l i) (lastD (K.cap D) D (K.V i))

/-- All smaller laws are available. -/
def Avail (Λ : Labs) (V : ℕ → ℝ → ℝ) (β K amin σ S : ℝ) : Prop :=
  ∀ k < Λ.t.size, ∀ a d : ℝ, amin ≤ a → a ≤ σ → 0 < d → Kid S β K a d (Λ.T k) (Λ.C k) (V k d)

/-- One action is a valid step at parent allowance `D`. -/
def StepAt (Λ : Labs) (V : ℕ → ℝ → ℝ) (β amin σ : ℝ) (Q : Link) (A : Act) : Prop :=
  ∀ S K D : ℝ, 0 < S → 0 < K → 0 < D → D < 1 → Avail Λ V β K amin σ S →
    (∀ i < Q.v.size, 0 < lastD (Q.cap D) D (Q.V i)) → load V Q A D < V A.k D →
    ∃ L, Valid S D (Λ.T A.k) (Λ.C A.k) L ∧ ex L cnt ≤ K * S ^ β * V A.k D

/-! ### Constants -/

def betaQ : ℚ := 50000 / 68469
def bitsB : List Bool := (List.range 90).map fun i => (50000 * 2 ^ (i + 1) / 68469) % 2 = 1
def UP : ℕ := 2 ^ 100
def aminQ : ℚ := 1 / 10 ^ 7
def sigQ : ℚ := 1 - 1 / 10 ^ 9

theorem bitsB_le : Power.expo bitsB ≤ betaQ := by native_decide

/-- Upper bound for `a ^ β`. -/
def upB (a : ℚ) : ℚ := mkRat (Power.upPow UP bitsB (a * UP).ceil.toNat UP) UP

theorem upB_le {a : ℚ} (h0 : 0 < a) (h1 : a ≤ 1) : (a : ℝ) ^ (betaQ : ℝ) ≤ (upB a : ℝ) := by
  have hU : 0 < UP := by norm_num [UP]
  have hU' : (0 : ℝ) < UP := by exact_mod_cast hU
  have h := Power.rpow_le hU bitsB (a := (a : ℝ)) (β := (betaQ : ℝ)) (x := (a * UP).ceil.toNat)
    (by exact_mod_cast h0) (by exact_mod_cast h1) (by
      rw [le_div_iff₀ hU']
      have h2 : a * UP ≤ ((a * UP).ceil : ℚ) := Rat.le_ceil
      have h3 : (a * UP).ceil ≤ ((a * UP).ceil.toNat : ℤ) := Int.self_le_toNat _
      have h4 : a * UP ≤ (((a * UP).ceil.toNat : ℤ) : ℚ) := h2.trans (by exact_mod_cast h3)
      exact_mod_cast h4) (by exact_mod_cast bitsB_le)
  refine h.trans (le_of_eq ?_)
  rw [upB, Rat.mkRat_eq_div]
  push_cast; rfl

/-- `ω a^β ≤ W (1 - R)`, and `a` is an admissible child size. -/
def wOk (ω a W R : ℚ) : Bool :=
  decide (0 ≤ ω ∧ aminQ ≤ a ∧ a ≤ sigQ ∧ ω * upB a ≤ W * (1 - R))

theorem w_ok {ω a W R : ℚ} (h : wOk ω a W R = true) {V : ℝ} (hV : 0 ≤ V) :
    ((aminQ : ℝ) ≤ a ∧ (a : ℝ) ≤ sigQ) ∧
      (ω : ℝ) * ((a : ℝ) ^ (betaQ : ℝ) * V) ≤ (W * V) * (1 - R) := by
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num [aminQ]) h2
  have a1 : a ≤ 1 := h3.trans (by norm_num [sigQ])
  have b := mul_le_mul_of_nonneg_left (upB_le a0 a1) (rc0 h1)
  have h4' : (ω : ℝ) * upB a ≤ W * (1 - R) := by exact_mod_cast h4
  have := mul_le_mul_of_nonneg_right (b.trans h4') hV
  exact ⟨⟨by exact_mod_cast h2, by exact_mod_cast h3⟩, by linarith⟩

/-! ### Ordinary rules -/

def ordLab (Λ : Labs) (A : Act) : Lab where
  t := Λ.T A.k
  c := Λ.C A.k
  lam := A.lam.getD 0 0
  te i := Λ.T (A.e i)
  ce i := Λ.C (A.e i)
  tl i := Λ.T (A.l i)
  cl i := Λ.C (A.l i)

/-- Facts about a tree with requested size one and its link. -/
def ordOk (Λ : Labs) (G : GQ) (Q : Link) : Bool :=
  Λ.ok && geoOk G && balOk G && decide (Q.u.size = G.n ∧ Q.v.size = G.n ∧ 0 < Q.d ∧ Q.d < 1)
  && decide (0 < rsum G.n G.q)
  && (List.range G.n).all (fun i => decide (G.y i = 1 ∧ 0 < Q.U i ∧ Q.d * Q.V i < 1)
      && wOk (G.w i) (G.a i) (Q.We i) (rsum G.n G.r) && wOk (G.q i) (G.b i) (Q.Wl i) (rsum G.n G.r))
  && Q.acts.all fun A => decide (A.k < Λ.t.size ∧ A.e 0 = 0)
      && (List.range G.n).all fun i => decide (A.e i < Λ.t.size ∧ A.l i < Λ.t.size)

noncomputable def ρ1 : ℕ → Fin 2 → ℝ := fun _ j => if j = 0 then 1 else 0

theorem ord_step {Λ : Labs} {G : GQ} {Q : Link} (h : ordOk Λ G Q = true) {A : Act} (hA : A ∈ Q.acts)
    {V : ℕ → ℝ → ℝ} (hV : ∀ k d, 0 ≤ V k d)
    (hT : ∀ D : ℝ, 0 < D → D < 1 → ∃ γ₀ : ℝ, γ₀ ≤ (1 - Q.cap D * Q.U 0) * (G.a 0 : ℝ) ^ 2 ∧
      ∃ (m : Mult) (κ : ℕ → ℝ), m.γ 0 = γ₀ ∧ (∀ n, ∃ R, Cert (Eu n) (G.wl fun _ => 1 - D) m R κ) ∧
        ∀ n, Transfer (Eu n) (G.wl fun _ => 1 - D) m κ (Λ.T A.k) (Λ.C A.k)
          (fun k => Q.cap D * Q.U k) (fun k => Λ.T (A.e k)) (fun k => Λ.C (A.e k))
          (fun i => lastD (Q.cap D) D (Q.V i)) (fun k => Λ.T (A.l k)) (fun k => Λ.C (A.l k))) :
    StepAt Λ V betaQ aminQ sigQ Q A := by
  simp only [ordOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6, h7⟩, _⟩, h9⟩, h10⟩ := h
  obtain ⟨⟨h11, h12⟩, h13⟩ := h10 A hA
  intro S K D hS hK hD0 hD1 hav hpos hload
  have hn : 0 < G.n := (geo_ok h2 fun _ => 0).n0
  obtain ⟨γ₀, g1, m, κ, g2, g3, g4⟩ := hT D hD0 hD1
  have hcap : 0 < Q.cap D := by
    have : (0 : ℝ) < Q.d := by exact_mod_cast h6
    unfold Link.cap; split_ifs
    exacts [lt_min hD0 this, this]
  have b := bal_ok (l' := fun _ => 1 - D) (y := fun _ => 1) (l := fun _ => 1 - D) (ρ := ρ1) hn h3
    (fun i _ j => by unfold ρ1; split_ifs <;> norm_num) (fun i _ => by simp [ρ1])
    (fun i hi => by rw [(h9 i hi).1.1.1]; simp [ρ1]) (fun i _ => by simp [ρ1])
  have lp : ∀ {k : ℕ}, k < Λ.t.size → (0 : ℝ) ≤ Λ.T k ∧ (0 : ℝ) ≤ Λ.C k := fun hk => Labs.nonneg h1 hk
  have h0 : A.e 0 = 0 := h12
  have z0 : (Λ.T 0 : ℚ) = 0 ∧ (Λ.C 0 : ℚ) = 0 := by
    simp only [Labs.ok, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
  have kidE : ∀ k < G.n, Kid S betaQ K (G.a k) (Q.cap D * Q.U k) (Λ.T (A.e k)) (Λ.C (A.e k))
      (V (A.e k) (Q.cap D * Q.U k)) := fun k hk => by
    have w := (w_ok (h9 k hk).1.2 (hV 0 0)).1
    exact hav _ (h13 k hk).1 _ _ w.1 w.2 (mul_pos hcap (by exact_mod_cast (h9 k hk).1.1.2.1))
  have kidL : ∀ i < G.n, Kid S betaQ K (G.b i) (lastD (Q.cap D) D (Q.V i)) (Λ.T (A.l i))
      (Λ.C (A.l i)) (V (A.l i) (lastD (Q.cap D) D (Q.V i))) := fun i hi => by
    have w := (w_ok (h9 i hi).2 (hV 0 0)).1
    exact hav _ (h13 i hi).2 _ _ w.1 w.2 (hpos i (by omega))
  refine ordinary (D := G.wl fun _ => 1 - D) (ρ := ρ1) (β := betaQ) hS hK hD0.le (lp h11).1
    (lp h11).2 ⟨geo_ok h2 _, b.1, ⟨m, κ, g2, g3, g4⟩, b.2⟩ g1 (by simp only [h0, z0]; simp)
    kidE kidL ?_
  have hR : (∑ i ∈ range G.n, (G.r i : ℝ)) = ((rsum G.n G.r : ℚ) : ℝ) := (rsum_cast _ _).symm
  have hR1 : (0 : ℝ) < 1 - ((rsum G.n G.r : ℚ) : ℝ) := by
    have := b.2
    change ∑ i ∈ range G.n, (G.r i : ℝ) < 1 at this
    rw [hR] at this; linarith
  show (∑ k ∈ range G.n, (G.w k : ℝ) * ((G.a k : ℝ) ^ (betaQ : ℝ) * V (A.e k) (Q.cap D * Q.U k)))
      + ∑ i ∈ range G.n, (G.q i : ℝ) * ((G.b i : ℝ) ^ (betaQ : ℝ)
        * V (A.l i) (lastD (Q.cap D) D (Q.V i))) < V A.k D * (1 - ∑ i ∈ range G.n, (G.r i : ℝ))
  rw [hR]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hload hR1)
  rw [load, h4, h5, add_mul, sum_mul, sum_mul]
  exact add_le_add (sum_le_sum fun k hk => (w_ok (h9 k (mem_range.1 hk)).1.2 (hV _ _)).2)
    (sum_le_sum fun i hi => (w_ok (h9 i (mem_range.1 hi)).2 (hV _ _)).2)

/-- Largest demand on `κ` over all actions (not trusted). -/
def needK (Λ : Labs) (m : MQ) (n : ℕ) (e : Act → ℕ → ℕ) (acts : List Act) : Arr :=
  tab n fun i => if i = 0 then 0 else
    max 0 (m.pi i * acts.foldl (fun c A => max c (Λ.C (e A i))) 0 - 2 * m.u i)

def chiOf (G : GQ) (m : MQ) : ℚ := m.A₀ 0 / (m.M 0 * G.b 0 - G.y 0)

/-- Allowances paid for by one set of multipliers. -/
def gradOk (G : GQ) (m : MQ) (d : ℚ) (u v l : ℕ → ℚ) : Bool :=
  (List.range G.n).all fun i => decide ((i = 0 ∨ m.γ i ≤ m.pi i * ((1 - d * u i) * G.a i ^ 2))
    ∧ l i ≤ m.M i * ((1 - d * v i) * G.b i ^ 2))

def plainOk (Λ : Labs) (E : End) (Q : Link) : Bool :=
  let κ := needK Λ E.m E.G.n Act.e Q.acts
  let χ := chiOf E.G E.m
  ordOk Λ E.G Q && decide (Q.base = false) && decide (0 < χ)
  && decide (E.m.γ 0 ≤ (1 - Q.d * Q.U 0) * E.G.a 0 ^ 2)
  && gradOk E.G E.m Q.d Q.U Q.V (fun _ => 1 - Q.d)
  && E.ok κ.at && Q.acts.all fun A => endOk E.G E.m κ.at χ (ordLab Λ A)

theorem plain_step {Λ : Labs} {E : End} {Q : Link} (h : plainOk Λ E Q = true) {A : Act}
    (hA : A ∈ Q.acts) {V : ℕ → ℝ → ℝ} (hV : ∀ k d, 0 ≤ V k d) :
    StepAt Λ V betaQ aminQ sigQ Q A := by
  simp only [plainOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ord_step h1 hA hV fun D hD0 hD1 => ?_
  have hcap : Q.cap D = Q.d := by simp [Link.cap, h2]
  have h1' := h1
  simp only [ordOk, Bool.and_eq_true, decide_eq_true_eq] at h1'
  have hd1 : (Q.d : ℝ) < 1 := by exact_mod_cast h1'.1.1.1.2.2.2.2
  have hq : (0 : ℝ) < ∑ i ∈ range E.G.n, (E.G.q i : ℝ) := by
    rw [← rsum_cast]; exact_mod_cast h1'.1.1.2
  rw [hcap]
  simp only [gradOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h5
  refine ⟨E.m.γ 0, by exact_mod_cast h4, E.m.mult, _, rfl, fun n => ⟨_, (cert_of_ok h6 n).wl _⟩,
    fun n => transfer_single (end_ok (List.all_eq_true.1 h7 A hA)) h3 hq (fun k k1 k2 => ?_)
      fun i hi => ?_⟩
  · have := (h5 k k2).1.resolve_left (by omega)
    exact_mod_cast this
  · have := (h5 i hi).2
    have t : (1 : ℝ) - Q.d ≤ E.m.M i * ((1 - Q.d * Q.V i) * (E.G.b i : ℝ) ^ 2) := by
      exact_mod_cast this
    have hd : (0 : ℝ) < 1 - Q.d := by linarith
    have := mul_le_mul_of_nonneg_left t (by linarith : (0 : ℝ) ≤ 1 - D)
    refine le_of_mul_le_mul_right ?_ hd
    refine this.trans (le_of_eq ?_)
    rw [lastD]; field_simp; ring

/-! ### Interpolating rules -/

def mixGradOk (G : GQ) (m m' : MQ) (d : ℚ) (u v : ℕ → ℚ) : Bool :=
  decide (m.γ 0 ≤ G.a 0 ^ 2 ∧ m'.γ 0 ≤ G.a 0 ^ 2 * (1 - d * u 0))
  && (List.range G.n).all fun i =>
    let e := m.pi i * G.a i ^ 2
    let e' := m'.pi i * G.a i ^ 2
    decide (0 ≤ d * u i ∧ (i = 0 ∨ (m.γ i ≤ e ∧ m'.γ i ≤ e' - d * u i * max e e')) ∧ 0 ≤ v i ∧ v i ≤ 1
      ∧ 1 ≤ m.M i * G.b i ^ 2 ∧ 1 - d + d * v i ≤ m'.M i * G.b i ^ 2)

def mixOk (Λ : Labs) (E E' : End) (Q : Link) : Bool :=
  let κ := needK Λ E.m E.G.n Act.e Q.acts
  let κ' := needK Λ E'.m E.G.n Act.e Q.acts
  let χ := chiOf E.G E.m
  ordOk Λ E.G Q && decide (Q.base = true) && decide (0 < χ) && mixGradOk E.G E.m E'.m Q.d Q.U Q.V
  && E.ok κ.at && certOk E.G E'.m E'.x.at E'.σ E'.ord κ'.at
  && Q.acts.all fun A => endOk E.G E.m κ.at χ (ordLab Λ A) && endOk E.G E'.m κ'.at χ (ordLab Λ A)

theorem mix_step {Λ : Labs} {E E' : End} {Q : Link} (h : mixOk Λ E E' Q = true) {A : Act}
    (hA : A ∈ Q.acts) {V : ℕ → ℝ → ℝ} (hV : ∀ k d, 0 ≤ V k d) :
    StepAt Λ V betaQ aminQ sigQ Q A := by
  simp only [mixOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, h6'⟩, h7⟩ := h
  refine ord_step h1 hA hV fun D hD0 hD1 => ?_
  have hcap : Q.cap D = min D Q.d := by simp [Link.cap, h2]
  have h1' := h1
  simp only [ordOk, Bool.and_eq_true, decide_eq_true_eq] at h1'
  have hd0 : (0 : ℝ) < Q.d := by exact_mod_cast h1'.1.1.1.2.2.2.1
  have hd1 : (Q.d : ℝ) < 1 := by exact_mod_cast h1'.1.1.1.2.2.2.2
  have hq : (0 : ℝ) < ∑ i ∈ range E.G.n, (E.G.q i : ℝ) := by
    rw [← rsum_cast]; exact_mod_cast h1'.1.1.2
  rw [hcap]
  set a := min D (Q.d : ℝ) with ha
  have ha0 : 0 < a := lt_min hD0 hd0
  have had : a ≤ Q.d := min_le_right _ _
  set x : ℝ := a / Q.d with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := (div_le_one hd0).2 had
  have xa : x * Q.d = a := div_mul_cancel₀ _ hd0.ne'
  simp only [mixGradOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h5
  obtain ⟨⟨f1, f2⟩, f3⟩ := h5
  have hx' : 0 ≤ 1 - x := by linarith
  have e0 := List.all_eq_true.1 h7 A hA
  rw [Bool.and_eq_true] at e0
  obtain ⟨e1, e2⟩ := e0
  refine ⟨(1 - x) * E.m.γ 0 + x * E'.m.γ 0, ?_, Mult.mix x E.m.mult E'.m.mult, _, rfl,
    fun n => ⟨_, (Cert.mix x0 x1 (cert_of_ok h6 n) (cert_of_ok h6' n)).wl _⟩,
    fun n => transfer_mix x0 x1 (end_ok e1) (end_ok e2) h3 hq (fun k k1 k2 => ?_) fun i hi => ?_⟩
  · have g1 : (E.m.γ 0 : ℝ) ≤ (E.G.a 0 : ℝ) ^ 2 := by exact_mod_cast f1
    have g2 : (E'.m.γ 0 : ℝ) ≤ (E.G.a 0 : ℝ) ^ 2 * (1 - Q.d * Q.U 0) := by exact_mod_cast f2
    have := add_le_add (mul_le_mul_of_nonneg_left g1 hx') (mul_le_mul_of_nonneg_left g2 x0)
    refine this.trans (le_of_eq ?_)
    rw [← xa]; ring
  · obtain ⟨g0, g1, -⟩ := f3 k k2
    obtain ⟨g1, g2⟩ := g1.resolve_left (by omega)
    set p : ℝ := (E.m.pi k : ℝ) * (E.G.a k : ℝ) ^ 2 with hp
    set p' : ℝ := (E'.m.pi k : ℝ) * (E.G.a k : ℝ) ^ 2 with hp'
    have g1' : (E.m.γ k : ℝ) ≤ p := by rw [hp]; exact_mod_cast g1
    have g2' : (E'.m.γ k : ℝ) ≤ p' - Q.d * Q.U k * max p p' := by rw [hp, hp']; exact_mod_cast g2
    have g0' : (0 : ℝ) ≤ Q.d * Q.U k := by exact_mod_cast g0
    have hm : (1 - x) * p + x * p' ≤ max p p' := by
      have := mul_le_mul_of_nonneg_left (le_max_left p p') hx'
      have := mul_le_mul_of_nonneg_left (le_max_right p p') x0
      linarith
    have := add_le_add (mul_le_mul_of_nonneg_left g1' hx') (mul_le_mul_of_nonneg_left g2' x0)
    have h8 := mul_le_mul_of_nonneg_left hm (mul_nonneg x0 g0')
    have e : ((1 - x) * (E.m.pi k : ℝ) + x * E'.m.pi k) * ((1 - a * Q.U k) * (E.G.a k : ℝ) ^ 2)
        = (1 - x) * p + x * p' - x * (Q.d * Q.U k) * ((1 - x) * p + x * p') := by
      rw [← xa, hp, hp']; ring
    rw [e]
    linarith
  · obtain ⟨-, -, g1, g2, g3, g4⟩ := f3 i hi
    have g1' : (0 : ℝ) ≤ Q.V i := rc0 g1
    have g2' : (Q.V i : ℝ) ≤ 1 := by exact_mod_cast g2
    have g3' : (1 : ℝ) ≤ E.m.M i * (E.G.b i : ℝ) ^ 2 := by exact_mod_cast g3
    have g4' : (1 : ℝ) - Q.d + Q.d * Q.V i ≤ E'.m.M i * (E.G.b i : ℝ) ^ 2 := by exact_mod_cast g4
    have ha1 : 0 < 1 - a := by linarith
    have k1 : 1 - a + a * Q.V i ≤ ((1 - x) * E.m.M i + x * E'.m.M i) * (E.G.b i : ℝ) ^ 2 := by
      have := add_le_add (mul_le_mul_of_nonneg_left g3' hx') (mul_le_mul_of_nonneg_left g4' x0)
      rw [← xa]; linarith
    have k2 : 0 ≤ 1 - a * Q.V i := by nlinarith
    have k3 : 1 - a ≤ (1 - a + a * Q.V i) * (1 - a * Q.V i) := by
      have : 0 ≤ a ^ 2 * (Q.V i * (1 - Q.V i)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg g1' (by linarith))
      nlinarith
    have k4 := k3.trans (mul_le_mul_of_nonneg_right k1 k2)
    have := mul_le_mul_of_nonneg_left k4 (by linarith : (0 : ℝ) ≤ 1 - D)
    refine le_of_mul_le_mul_right ?_ ha1
    refine this.trans (le_of_eq ?_)
    rw [lastD]; field_simp; ring

end Rec
