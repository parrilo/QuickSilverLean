import LeanCertificates.Upper.Model

/-!
# Paired rules checked against a link

The children of a pair are listed in one link: early entries are the first calls of the head, its
last calls, the first calls of the left tail and those of the right tail; last entries are the last
calls of the two tails. The first call of each tail is replaced by the head, so its weight is zero.
-/

open Finset GD

namespace Rec

def subLab (Λ : Labs) (t c lam : ℚ) (e l : ℕ → ℕ) : Lab :=
  ⟨t, c, lam, fun i => Λ.T (e i), fun i => Λ.C (e i), fun i => Λ.T (l i), fun i => Λ.C (l i)⟩

/-- Checks of a tail that do not depend on the action. -/
def tailOk (E : End) (d : ℚ) (u v : ℕ → ℚ) (κ : Arr) (χ : ℚ) : Bool :=
  geoOk E.G && balOk E.G && decide (0 < rsum E.G.n E.G.q) && decide (0 < χ)
  && (List.range E.G.n).all (fun i => decide (E.G.y i = 1 ∧ E.G.r i = 0))
  && gradOk E.G E.m d u v (fun _ => 1 - d) && E.ok κ.at

theorem tail_tree {E : End} {d : ℚ} {u v : ℕ → ℚ} {κ : Arr} {χ : ℚ}
    (h : tailOk E d u v κ χ = true) (hd1 : d < 1) {A : Lab} (hA : endOk E.G E.m κ.at χ A = true)
    {D : ℝ} (hD1 : D < 1) :
    Tree (E.G.wl fun _ => 1 - D) ρ1 (fun _ => 1) (fun _ => 1 - D) A.t A.c (E.m.γ 0)
      (fun k => d * u k) (fun k => A.te k) (fun k => A.ce k) (fun i => lastD d D (v i))
      (fun k => A.tl k) (fun k => A.cl k) := by
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [gradOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h5 h6
  have hn : 0 < E.G.n := (geo_ok h1 fun _ => 0).n0
  have hd1' : (d : ℝ) < 1 := by exact_mod_cast hd1
  have hq : (0 : ℝ) < ∑ i ∈ range E.G.n, (E.G.q i : ℝ) := by rw [← rsum_cast]; exact_mod_cast h3
  have b := bal_ok (l' := fun _ => 1 - D) (y := fun _ => 1) (l := fun _ => 1 - D) (ρ := ρ1) hn h2
    (fun i _ j => by unfold ρ1; split_ifs <;> norm_num) (fun i _ => by simp [ρ1])
    (fun i hi => by rw [(h5 i hi).1]; simp [ρ1]) (fun i _ => by simp [ρ1])
  refine ⟨geo_ok h1 _, b.1, ⟨E.m.mult, _, rfl, fun n => ⟨_, (cert_of_ok h7 n).wl _⟩, fun n =>
    transfer_single (end_ok hA) h4 hq (fun k k1 k2 => ?_) fun i hi => ?_⟩, b.2⟩
  · have := (h6 k k2).1.resolve_left (by omega)
    exact_mod_cast this
  · have t : (1 : ℝ) - d ≤ E.m.M i * ((1 - d * v i) * (E.G.b i : ℝ) ^ 2) := by
      exact_mod_cast (h6 i hi).2
    have hd : (0 : ℝ) < 1 - d := by linarith
    have := mul_le_mul_of_nonneg_left t (by linarith : (0 : ℝ) ≤ 1 - D)
    refine le_of_mul_le_mul_right ?_ hd
    refine this.trans (le_of_eq ?_)
    rw [lastD]; field_simp; ring

/-- Checks of a head: `y1` is the second requested size, `l0`, `l1` the gradient coefficients. -/
def headOk (E : End) (mix : ℕ → ℚ) (y1 l0 l1 d : ℚ) (u v : ℕ → ℚ) (κ : Arr) (χ : ℚ) : Bool :=
  geoOk E.G && balOk E.G && decide (0 < rsum E.G.n E.G.q) && decide (0 < χ)
  && (List.range E.G.n).all (fun i => decide (0 ≤ mix i ∧ mix i ≤ 1
      ∧ E.G.y i = (1 - mix i) + mix i * y1 ∧ E.G.l i = (1 - mix i) * l0 + mix i * l1))
  && decide (E.m.γ 0 ≤ (1 - d * u 0) * E.G.a 0 ^ 2)
  && gradOk E.G E.m d u v E.G.l && E.ok κ.at

noncomputable def ρm (mix : ℕ → ℚ) : ℕ → Fin 2 → ℝ := fun i => ![1 - (mix i : ℝ), (mix i : ℝ)]

theorem head_tree {E : End} {mix : ℕ → ℚ} {y1 l0 l1 d : ℚ} {u v : ℕ → ℚ} {κ : Arr} {χ : ℚ}
    (h : headOk E mix y1 l0 l1 d u v κ χ = true) {A : Lab} (hA : endOk E.G E.m κ.at χ A = true) :
    Tree (E.G.wl fun i => E.G.l i) (ρm mix) ![1, (y1 : ℝ)] ![(l0 : ℝ), (l1 : ℝ)] A.t A.c (E.m.γ 0)
      (fun k => d * u k) (fun k => A.te k) (fun k => A.ce k) (fun i => d * v i)
      (fun k => A.tl k) (fun k => A.cl k) := by
  simp only [headOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h6⟩, h7⟩ := h
  simp only [gradOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h5 h6
  have hn : 0 < E.G.n := (geo_ok h1 fun _ => 0).n0
  have hq : (0 : ℝ) < ∑ i ∈ range E.G.n, (E.G.q i : ℝ) := by rw [← rsum_cast]; exact_mod_cast h3
  have b := bal_ok (l' := fun i => E.G.l i) (y := ![1, (y1 : ℝ)]) (l := ![(l0 : ℝ), (l1 : ℝ)])
    (ρ := ρm mix) hn h2
    (fun i hi j => by
      obtain ⟨g1, g2, _⟩ := h5 i hi
      have g1' : (0 : ℝ) ≤ mix i := rc0 g1
      have g2' : (mix i : ℝ) ≤ 1 := by exact_mod_cast g2
      fin_cases j
      · show (0 : ℝ) ≤ 1 - mix i; linarith
      · exact g1')
    (fun i _ => by rw [Fin.sum_univ_two]; show (1 : ℝ) - mix i + mix i = 1; ring)
    (fun i hi => by
      rw [(h5 i hi).2.2.1, Fin.sum_univ_two]
      show (((1 - mix i) + mix i * y1 : ℚ) : ℝ) = (1 - (mix i : ℝ)) * 1 + mix i * y1
      push_cast; ring)
    (fun i hi => by
      show ((E.G.l i : ℚ) : ℝ) = _
      rw [(h5 i hi).2.2.2, Fin.sum_univ_two]
      show (((1 - mix i) * l0 + mix i * l1 : ℚ) : ℝ) = (1 - (mix i : ℝ)) * l0 + mix i * l1
      push_cast; ring)
  exact ⟨geo_ok h1 _, b.1, ⟨E.m.mult, _, rfl, fun n => ⟨_, (cert_of_ok h7 n).wl _⟩, fun n =>
    transfer_single (end_ok hA) h4 hq
      (fun k k1 k2 => by have := (h6 k k2).1.resolve_left (by omega); exact_mod_cast this)
      fun i hi => by have := (h6 i hi).2; exact_mod_cast this⟩, b.2⟩

/-- One model of paired type. -/
structure PairM where
  H : End
  L : End
  R : End
  mix : Arr

def PairM.n (P : PairM) : ℕ := P.H.G.n
def PairM.i1 (P : PairM) : ℕ := P.H.G.n + P.H.G.n
def PairM.i2 (P : PairM) : ℕ := P.H.G.n + P.H.G.n + P.L.G.n
def PairM.s (P : PairM) : ℚ := P.L.G.a 0
def PairM.R0 (P : PairM) : ℚ := rsum P.H.G.n P.H.G.r
def PairM.p0 (P : PairM) : ℚ := rsum P.H.G.n fun i => P.H.G.q i * (1 - P.mix.at i)
def PairM.p1 (P : PairM) : ℚ := rsum P.H.G.n fun i => P.H.G.q i * P.mix.at i

def PairM.labH (Λ : Labs) (P : PairM) (A : Act) : Lab :=
  subLab Λ 0 0 0 A.e fun i => A.e (P.n + i)
def PairM.labL (Λ : Labs) (P : PairM) (A : Act) : Lab :=
  subLab Λ (Λ.T A.k) (Λ.C A.k) (A.lam.getD 0 0) (fun i => A.e (P.i1 + i)) A.l
def PairM.labR (Λ : Labs) (P : PairM) (A : Act) : Lab :=
  subLab Λ (Λ.T A.k) (Λ.C A.k) (A.lam.getD 1 0) (fun i => A.e (P.i2 + i))
    fun i => A.l (P.L.G.n + i)

/-- Size and weight checks of a pair. -/
def sizesOk (Λ : Labs) (P : PairM) (Q : Link) : Bool :=
  Λ.ok && decide (Q.base = false ∧ Q.u.size = P.i2 + P.R.G.n ∧ Q.v.size = P.L.G.n + P.R.G.n
    ∧ 0 < Q.d ∧ Q.d < 1 ∧ 0 < P.s ∧ 0 < P.R.G.a 0
    ∧ (P.L.m.γ 0 ≤ P.s ^ 2 ∨ P.R.m.γ 0 ≤ P.R.G.a 0 ^ 2))
  && decide (0 ≤ Q.We P.i1 ∧ 0 ≤ Q.We P.i2 ∧ 0 ≤ P.p0 ∧ 0 ≤ P.p1)
  && (List.range Q.u.size).all (fun i => decide (0 < Q.U i))
  && (List.range P.n).all (fun i => wOk (P.H.G.w i) (P.s * P.H.G.a i) (Q.We i) P.R0
      && wOk (P.H.G.q i) (P.s * P.H.G.b i) (Q.We (P.n + i)) P.R0)
  && (List.range P.L.G.n).all (fun i =>
      (decide (i = 0) || wOk (P.p0 * P.L.G.w i) (P.L.G.a i) (Q.We (P.i1 + i)) P.R0)
      && wOk (P.p0 * P.L.G.q i) (P.L.G.b i) (Q.Wl i) P.R0)
  && (List.range P.R.G.n).all (fun i =>
      (decide (i = 0) || wOk (P.p1 * P.R.G.w i) (P.R.G.a i) (Q.We (P.i2 + i)) P.R0)
      && wOk (P.p1 * P.R.G.q i) (P.R.G.b i) (Q.Wl (P.L.G.n + i)) P.R0)
  && Q.acts.all fun A => decide (A.k < Λ.t.size ∧ A.e 0 = 0)
      && (List.range Q.u.size).all (fun i => decide (A.e i < Λ.t.size))
      && (List.range Q.v.size).all fun i => decide (A.l i < Λ.t.size)

def pairOk (Λ : Labs) (P : PairM) (Q : Link) : Bool :=
  let κ₀ := needK Λ P.H.m P.n Act.e Q.acts
  let κ₁ := needK Λ P.L.m P.L.G.n (fun A i => A.e (P.i1 + i)) Q.acts
  let κ₂ := needK Λ P.R.m P.R.G.n (fun A i => A.e (P.i2 + i)) Q.acts
  let χ₀ := chiOf P.H.G P.H.m
  let χ₁ := chiOf P.L.G P.L.m
  let χ₂ := chiOf P.R.G P.R.m
  sizesOk Λ P Q
  && headOk P.H P.mix.at (P.R.G.a 0 / P.s) (P.L.m.γ 0 / P.s ^ 2) (P.R.m.γ 0 / P.s ^ 2) Q.d Q.U
      (fun i => Q.U (P.n + i)) κ₀ χ₀
  && tailOk P.L Q.d (fun i => Q.U (P.i1 + i)) Q.V κ₁ χ₁
  && tailOk P.R Q.d (fun i => Q.U (P.i2 + i)) (fun i => Q.V (P.L.G.n + i)) κ₂ χ₂
  && Q.acts.all fun A => endOk P.H.G P.H.m κ₀.at χ₀ (P.labH Λ A)
      && endOk P.L.G P.L.m κ₁.at χ₁ (P.labL Λ A) && endOk P.R.G P.R.m κ₂.at χ₂ (P.labR Λ A)

theorem pull {s : Finset ℕ} {f g : ℕ → ℝ} {T : ℝ} (h : ∀ k ∈ s, f k ≤ g k * T) :
    ∑ k ∈ s, f k ≤ (∑ k ∈ s, g k) * T := by
  rw [sum_mul]; exact sum_le_sum h

theorem pull' {s : Finset ℕ} {p : ℚ} {w : ℕ → ℚ} {f g : ℕ → ℝ} {T : ℝ}
    (h : ∀ k ∈ s, ((p * w k : ℚ) : ℝ) * f k ≤ g k * T) :
    (p : ℝ) * ∑ k ∈ s, (w k : ℝ) * f k ≤ (∑ k ∈ s, g k) * T := by
  rw [mul_sum]
  refine pull fun k hk => ?_
  have := h k hk
  push_cast at this
  rw [← mul_assoc]; exact this

theorem gather {T H₁ H₂ p₀ p₁ L₁ L₂ R₁ R₂ w₁ w₂ w₃ w₄ w₅ w₆ z₁ z₂ : ℝ} (hT : 0 ≤ T)
    (b1 : H₁ ≤ w₁ * T) (b2 : H₂ ≤ w₂ * T) (b3 : p₀ * L₁ ≤ w₃ * T) (b4 : p₁ * R₁ ≤ w₄ * T)
    (b5 : p₀ * L₂ ≤ w₅ * T) (b6 : p₁ * R₂ ≤ w₆ * T) (c1 : 0 ≤ z₁) (c2 : 0 ≤ z₂) :
    H₁ + H₂ + (p₀ * (L₁ + L₂) + p₁ * (R₁ + R₂))
      ≤ (w₁ + w₂ + (z₁ + w₃) + (z₂ + w₄) + (w₅ + w₆)) * T := by
  have := mul_nonneg c1 hT
  have := mul_nonneg c2 hT
  linarith

theorem pair_step {Λ : Labs} {P : PairM} {Q : Link} (h : pairOk Λ P Q = true) {A : Act}
    (hA : A ∈ Q.acts) {V : ℕ → ℝ → ℝ} (hV : ∀ k d, 0 ≤ V k d) :
    StepAt Λ V betaQ aminQ sigQ Q A := by
  simp only [pairOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hs, hh⟩, hl⟩, hr⟩, hacts⟩ := h
  have ha := List.all_eq_true.1 hacts A hA
  simp only [Bool.and_eq_true] at ha
  obtain ⟨⟨a0, a1⟩, a2⟩ := ha
  simp only [sizesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, g1, g2, g3, g4, g5, g6, g7, g8⟩, k1, k2, k3, k4⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  obtain ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ := h6 A hA
  intro S K D hS hK hD0 hD1 hav hpos hload
  have hcap : Q.cap D = Q.d := by simp [Link.cap, g1]
  rw [hcap] at hpos
  have T0 := head_tree hh a0
  have T1 := tail_tree hl g5 a1 hD1
  have T2 := tail_tree hr g5 a2 hD1
  have s0 : (0 : ℝ) < P.s := by exact_mod_cast g6
  have lp : ∀ {k : ℕ}, k < Λ.t.size → (0 : ℝ) ≤ Λ.T k ∧ (0 : ℝ) ≤ Λ.C k :=
    fun hk => Labs.nonneg h1 hk
  have z0 : (Λ.T 0 : ℚ) = 0 ∧ (Λ.C 0 : ℚ) = 0 := by
    simp only [Labs.ok, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
  have i1e : P.i1 = P.n + P.n := rfl
  have i2e : P.i2 = P.n + P.n + P.L.G.n := rfl
  have hd0 : (0 : ℝ) < Q.d := by exact_mod_cast g4
  -- children
  have ke : ∀ i < Q.u.size, ∀ a : ℚ, (aminQ : ℝ) ≤ a ∧ (a : ℝ) ≤ sigQ →
      Kid S betaQ K a (Q.d * Q.U i) (Λ.T (A.e i)) (Λ.C (A.e i)) (V (A.e i) (Q.d * Q.U i)) :=
    fun i hi a w => hav _ (m3 i hi) _ _ w.1 w.2 (mul_pos hd0 (by exact_mod_cast h2 i hi))
  have kl : ∀ i < Q.v.size, ∀ a : ℚ, (aminQ : ℝ) ≤ a ∧ (a : ℝ) ≤ sigQ →
      Kid S betaQ K a (lastD Q.d D (Q.V i)) (Λ.T (A.l i)) (Λ.C (A.l i))
        (V (A.l i) (lastD Q.d D (Q.V i))) :=
    fun i hi a w => hav _ (m4 i hi) _ _ w.1 w.2 (hpos i hi)
  have e0 : ((P.R.G.a 0 / P.s : ℚ) : ℝ) = P.R.G.a 0 / P.s := by push_cast; rfl
  have p0e : ∑ i ∈ range P.H.G.n, (P.H.G.q i : ℝ) * ρm P.mix.at i 0 = P.p0 := by
    rw [PairM.p0, rsum_cast]; exact sum_congr rfl fun i _ => by push_cast; rfl
  have p1e : ∑ i ∈ range P.H.G.n, (P.H.G.q i : ℝ) * ρm P.mix.at i 1 = P.p1 := by
    rw [PairM.p1, rsum_cast]; exact sum_congr rfl fun i _ => by push_cast; rfl
  have hR : (∑ i ∈ range P.H.G.n, (P.H.G.r i : ℝ)) = (P.R0 : ℝ) := (rsum_cast _ _).symm
  have hR1 : (0 : ℝ) < 1 - P.R0 := by
    have := T0.r1
    change ∑ i ∈ range P.H.G.n, (P.H.G.r i : ℝ) < 1 at this
    rw [hR] at this; linarith
  have rz : ∀ {E : End} {d : ℚ} {u v : ℕ → ℚ} {κ : Arr} {χ : ℚ}, tailOk E d u v κ χ = true →
      ∀ i < E.G.n, (E.G.r i : ℝ) = 0 := fun h i hi => by
    simp only [tailOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    rw [(h.1.1.2 i hi).2]; norm_num
  have hg0 : (P.H.m.γ 0 : ℝ) ≤ (1 - Q.d * Q.U 0) * (P.H.G.a 0 : ℝ) ^ 2 := by
    simp only [headOk, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact_mod_cast hh.1.1.2
  refine paired (D₀ := P.H.G.wl fun i => P.H.G.l i)
    (D := ![P.L.G.wl fun _ => 1 - D, P.R.G.wl fun _ => 1 - D]) (ρ₀ := ρm P.mix.at)
    (ρ := ![ρ1, ρ1]) (s := P.s) (y := ![1, ((P.R.G.a 0 / P.s : ℚ) : ℝ)])
    (l := ![((P.L.m.γ 0 / P.s ^ 2 : ℚ) : ℝ), ((P.R.m.γ 0 / P.s ^ 2 : ℚ) : ℝ)])
    (γ₀ := ![(P.L.m.γ 0 : ℝ), (P.R.m.γ 0 : ℝ)]) (g₀ := P.H.m.γ 0)
    (d := fun k => Q.d * Q.U k) (t' := fun k => Λ.T (A.e k)) (c' := fun k => Λ.C (A.e k))
    (db := fun i => Q.d * Q.U (P.n + i)) (tb := fun i => Λ.T (A.e (P.n + i)))
    (cb := fun i => Λ.C (A.e (P.n + i)))
    (d' := ![fun k => Q.d * Q.U (P.i1 + k), fun k => Q.d * Q.U (P.i2 + k)])
    (t'' := ![fun k => Λ.T (A.e (P.i1 + k)), fun k => Λ.T (A.e (P.i2 + k))])
    (c'' := ![fun k => Λ.C (A.e (P.i1 + k)), fun k => Λ.C (A.e (P.i2 + k))])
    (db' := ![fun i => lastD Q.d D (Q.V i), fun i => lastD Q.d D (Q.V (P.L.G.n + i))])
    (tb' := ![fun i => Λ.T (A.l i), fun i => Λ.T (A.l (P.L.G.n + i))])
    (cb' := ![fun i => Λ.C (A.l i), fun i => Λ.C (A.l (P.L.G.n + i))])
    (v := fun k => V (A.e k) (Q.d * Q.U k))
    (vb := fun i => V (A.e (P.n + i)) (Q.d * Q.U (P.n + i)))
    (v' := ![fun k => V (A.e (P.i1 + k)) (Q.d * Q.U (P.i1 + k)),
      fun k => V (A.e (P.i2 + k)) (Q.d * Q.U (P.i2 + k))])
    (vb' := ![fun i => V (A.l i) (lastD Q.d D (Q.V i)),
      fun i => V (A.l (P.L.G.n + i)) (lastD Q.d D (Q.V (P.L.G.n + i)))])
    hS s0 hK hD0.le (lp m1).1 (lp m1).2 ?_ (Fin.forall_fin_two.2 ⟨T1, T2⟩)
    (Fin.forall_fin_two.2 ⟨rz hl, rz hr⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ hg0 ?_ ?_ ?_
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨⟨fun _ _ => hV _ _, fun _ _ => hV _ _⟩,
      ⟨fun _ _ => hV _ _, fun _ _ => hV _ _⟩⟩) ?_
  · have := T0
    simp only [PairM.labH, subLab, Rat.cast_zero] at this
    exact this
  · show (P.L.G.a 0 : ℝ) = P.s * 1
    rw [mul_one]; rfl
  · show (P.R.G.a 0 : ℝ) = P.s * ((P.R.G.a 0 / P.s : ℚ) : ℝ)
    rw [e0]; field_simp
  · show (P.L.m.γ 0 : ℝ) = (P.s : ℝ) ^ 2 * ((P.L.m.γ 0 / P.s ^ 2 : ℚ) : ℝ)
    push_cast; field_simp
  · show (P.R.m.γ 0 : ℝ) = (P.s : ℝ) ^ 2 * ((P.R.m.γ 0 / P.s ^ 2 : ℚ) : ℝ)
    push_cast; field_simp
  · rcases g8 with g8 | g8
    · refine Or.inl ⟨one_pos, ?_⟩
      show ((P.L.m.γ 0 / P.s ^ 2 : ℚ) : ℝ) ≤ (1 : ℝ) ^ 2
      have g8' : (P.L.m.γ 0 : ℝ) ≤ (P.s : ℝ) ^ 2 := by exact_mod_cast g8
      push_cast
      rw [one_pow]
      exact div_le_one_of_le₀ g8' (by positivity)
    · have a0 : (0 : ℝ) < P.R.G.a 0 := by exact_mod_cast g7
      refine Or.inr ⟨?_, ?_⟩
      · show (0 : ℝ) < ((P.R.G.a 0 / P.s : ℚ) : ℝ)
        rw [e0]; positivity
      · show ((P.R.m.γ 0 / P.s ^ 2 : ℚ) : ℝ) ≤ ((P.R.G.a 0 / P.s : ℚ) : ℝ) ^ 2
        have g8' : (P.R.m.γ 0 : ℝ) ≤ (P.R.G.a 0 : ℝ) ^ 2 := by exact_mod_cast g8
        push_cast
        rw [div_pow]
        exact div_le_div_of_nonneg_right g8' (by positivity)
  · simp only [m2, z0]; simp
  · intro k hk
    have w := (w_ok (h3 k hk).1 (hV 0 0)).1
    have := ke k (by rw [g2, i2e]; have : k < P.n := hk; omega) _ w
    push_cast at this
    exact this
  · intro i hi
    have w := (w_ok (h3 i hi).2 (hV 0 0)).1
    have := ke (P.n + i) (by rw [g2, i2e]; have : i < P.n := hi; omega) _ w
    push_cast at this
    exact this
  · intro k k1 hk
    have hk' : k < P.L.G.n := hk
    have w := (w_ok ((h4 k hk).1.resolve_left (by omega)) (hV 0 0)).1
    exact ke (P.i1 + k) (by rw [g2, i2e, i1e]; omega) _ w
  · intro k k1 hk
    have hk' : k < P.R.G.n := hk
    have w := (w_ok ((h5 k hk).1.resolve_left (by omega)) (hV 0 0)).1
    exact ke (P.i2 + k) (by rw [g2]; omega) _ w
  · intro i hi
    have hi' : i < P.L.G.n := hi
    exact kl i (by rw [g3]; omega) _ (w_ok (h4 i hi).2 (hV 0 0)).1
  · intro i hi
    have hi' : i < P.R.G.n := hi
    exact kl (P.L.G.n + i) (by rw [g3]; omega) _ (w_ok (h5 i hi).2 (hV 0 0)).1
  · rw [Fin.sum_univ_two]
    show (∑ k ∈ range P.H.G.n, (P.H.G.w k : ℝ)
          * (((P.s : ℝ) * P.H.G.a k) ^ (betaQ : ℝ) * V (A.e k) (Q.d * Q.U k)))
        + (∑ i ∈ range P.H.G.n, (P.H.G.q i : ℝ)
          * (((P.s : ℝ) * P.H.G.b i) ^ (betaQ : ℝ) * V (A.e (P.n + i)) (Q.d * Q.U (P.n + i))))
        + ((∑ i ∈ range P.H.G.n, (P.H.G.q i : ℝ) * ρm P.mix.at i 0)
            * ((∑ k ∈ Ico 1 P.L.G.n, (P.L.G.w k : ℝ) * ((P.L.G.a k : ℝ) ^ (betaQ : ℝ)
                * V (A.e (P.i1 + k)) (Q.d * Q.U (P.i1 + k))))
              + ∑ i ∈ range P.L.G.n, (P.L.G.q i : ℝ) * ((P.L.G.b i : ℝ) ^ (betaQ : ℝ)
                * V (A.l i) (lastD Q.d D (Q.V i))))
          + (∑ i ∈ range P.H.G.n, (P.H.G.q i : ℝ) * ρm P.mix.at i 1)
            * ((∑ k ∈ Ico 1 P.R.G.n, (P.R.G.w k : ℝ) * ((P.R.G.a k : ℝ) ^ (betaQ : ℝ)
                * V (A.e (P.i2 + k)) (Q.d * Q.U (P.i2 + k))))
              + ∑ i ∈ range P.R.G.n, (P.R.G.q i : ℝ) * ((P.R.G.b i : ℝ) ^ (betaQ : ℝ)
                * V (A.l (P.L.G.n + i)) (lastD Q.d D (Q.V (P.L.G.n + i))))))
      < V A.k D * (1 - ∑ i ∈ range P.H.G.n, (P.H.G.r i : ℝ))
    rw [p0e, p1e, hR]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hload hR1)
    rw [load, g2, g3, i2e, sum_range_add, sum_range_add, sum_range_add, sum_range_add]
    simp only [hcap]
    have b1 := pull (s := range P.H.G.n) fun k hk => (w_ok (h3 k (mem_range.1 hk)).1
      (hV (A.e k) (Q.d * Q.U k))).2
    have b2 := pull (s := range P.H.G.n) fun k hk => (w_ok (h3 k (mem_range.1 hk)).2
      (hV (A.e (P.n + k)) (Q.d * Q.U (P.n + k)))).2
    have b3 := pull' (s := Ico 1 P.L.G.n) fun k hk => (w_ok ((h4 k (mem_Ico.1 hk).2).1.resolve_left
      (by have := (mem_Ico.1 hk).1; omega)) (hV (A.e (P.i1 + k)) (Q.d * Q.U (P.i1 + k)))).2
    have b4 := pull' (s := Ico 1 P.R.G.n) fun k hk => (w_ok ((h5 k (mem_Ico.1 hk).2).1.resolve_left
      (by have := (mem_Ico.1 hk).1; omega)) (hV (A.e (P.i2 + k)) (Q.d * Q.U (P.i2 + k)))).2
    have b5 := pull' (s := range P.L.G.n) fun k hk => (w_ok (h4 k (mem_range.1 hk)).2
      (hV (A.l k) (lastD Q.d D (Q.V k)))).2
    have b6 := pull' (s := range P.R.G.n) fun k hk => (w_ok (h5 k (mem_range.1 hk)).2
      (hV (A.l (P.L.G.n + k)) (lastD Q.d D (Q.V (P.L.G.n + k))))).2
    have hnL : 0 < P.L.G.n := T1.ok.n0
    have hnR : 0 < P.R.G.n := T2.ok.n0
    rw [r0 hnL fun x => (Q.We (P.n + P.n + x) : ℝ) * V (A.e (P.n + P.n + x)) (Q.d * Q.U (P.n + P.n + x)),
      r0 hnR fun x => (Q.We (P.n + P.n + P.L.G.n + x) : ℝ) * V (A.e (P.n + P.n + P.L.G.n + x))
        (Q.d * Q.U (P.n + P.n + P.L.G.n + x))]
    have c1 : 0 ≤ (Q.We (P.n + P.n + 0) : ℝ) * V (A.e (P.n + P.n + 0)) (Q.d * Q.U (P.n + P.n + 0)) :=
      mul_nonneg (rc0 k1) (hV _ _)
    have c2 : 0 ≤ (Q.We (P.n + P.n + P.L.G.n + 0) : ℝ) * V (A.e (P.n + P.n + P.L.G.n + 0))
        (Q.d * Q.U (P.n + P.n + P.L.G.n + 0)) := mul_nonneg (rc0 k2) (hV _ _)
    push_cast at b1 b2
    exact gather hR1.le b1 b2 b3 b4 b5 b6 c1 c2

end Rec
