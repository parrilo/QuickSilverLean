import LeanCertificates.Upper.Core

/-!
# Soundness of a certificate
-/

open scoped RealInnerProductSpace
open Finset

namespace Rec

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- All last calls together. The point `μ` is the weighted mean of their mean outputs. -/
theorem term_sum {F : V → ℝ} {G : V → V} (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y) {D : Geo}
    {m : Mult} {κ : ℕ → ℝ} {t c : ℝ} {d t' c' db tb cb : ℕ → ℝ} (hD : D.Ok)
    (hT : Transfer V D m κ t c d t' c' db tb cb) (T : ℕ → WLaw) (E : ℕ → Draw → ℝ)
    (Z : ℕ → Draw → V) (s : ℕ → V)
    (h0 : ∀ i < D.n, ∀ a ∈ T i, 0 ≤ a.1) (h1 : ∀ i < D.n, ex (T i) (fun _ => 1) = 1)
    (hv : ∀ i < D.n, ∀ y, 0 ≤ ex (T i) fun a =>
      lab F G (D.b i) (db i) (tb i) (cb i) (s i) (E i a) (Z i a) y)
    (hu : ∀ i < D.n, ∀ y, 0 ≤ ex (T i) fun a => cmp F (D.b i) (s i) (E i a) (Z i a) y)
    (u Y μ : V) (hμ : ∑ i ∈ range D.n, (D.q i * m.A₀ i) • (exv (T i) (Z i) - μ) = 0) :
    (∑ i ∈ range D.n, D.q i * (2 * (m.M i * D.b i - D.y i) * F μ
        - m.A i * (2 * D.b i * F u + ‖s i - u‖ ^ 2) - m.B i * (2 * D.b i * F μ + ‖s i - μ‖ ^ 2)
        + (m.A i - m.ρ i) * ‖u - μ‖ ^ 2)) + m.diag * ‖Y - μ‖ ^ 2
      ≤ ∑ i ∈ range D.n, D.q i * ex (T i) fun a => E i a - 2 * D.y i * F (Z i a)
          - D.l i * ‖G (Z i a)‖ ^ 2 + t * cmp F (D.b i) (s i) (E i a) (Z i a) Y
          + c * ‖Z i a - Y‖ ^ 2 := by
  obtain ⟨χ, hχ, hA⟩ := hT.center
  obtain ⟨lam, σ, hσ, hs⟩ := hT.stop
  set v : V := (2 / χ) • G μ - (2 : ℝ) • (u - μ) - (2 * lam) • (Y - μ) with hvdef
  have h : ∀ i ∈ range D.n, D.q i * (2 * (m.M i * D.b i - D.y i) * F μ
        - m.A i * (2 * D.b i * F u + ‖s i - u‖ ^ 2) - m.B i * (2 * D.b i * F μ + ‖s i - μ‖ ^ 2)
        + (m.A i - m.ρ i) * ‖u - μ‖ ^ 2) + D.q i * σ i * ‖Y - μ‖ ^ 2
        + ⟪(D.q i * m.A₀ i) • (exv (T i) (Z i) - μ), v⟫
      ≤ D.q i * ex (T i) fun a => E i a - 2 * D.y i * F (Z i a)
          - D.l i * ‖G (Z i a)‖ ^ 2 + t * cmp F (D.b i) (s i) (E i a) (Z i a) Y
          + c * ‖Z i a - Y‖ ^ 2 := by
    intro i hi
    have hi := mem_range.1 hi
    obtain ⟨a1, a2⟩ := hA i hi
    have b1 := stop_bound (y := D.y i) hF (hD.b0 i hi) (hT.last_t i hi) (hT.last_grad i hi) (hs i hi)
      (h0 i hi) (h1 i hi) (s i) (E i) (Z i) (hv i hi) (hu i hi) u μ Y
    have b2 := ex_jensen hF (T i) (h0 i hi) (h1 i hi) (Z i)
    have b3 := hF μ (exv (T i) (Z i))
    have b4 : m.M i * D.b i - D.y i = m.A₀ i / χ := by rw [a1]; field_simp
    have b5 : 0 ≤ 2 * (m.M i * D.b i - D.y i) := by rw [b4]; positivity
    have b6 := mul_le_mul_of_nonneg_left (b3.trans b2) b5
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (hD.q0 i hi))
    · have b7 := mul_le_mul_of_nonneg_left b6 (hD.q0 i hi)
      have b8 : ⟪(D.q i * m.A₀ i) • (exv (T i) (Z i) - μ), v⟫
          = D.q i * (2 * (m.M i * D.b i - D.y i) * ⟪G μ, exv (T i) (Z i) - μ⟫
            - 2 * m.A₀ i * ⟪exv (T i) (Z i) - μ, u - μ⟫
            - 2 * lam * m.A₀ i * ⟪exv (T i) (Z i) - μ, Y - μ⟫) := by
        rw [hvdef, b4]
        generalize exv (T i) (Z i) - μ = δ, u - μ = u', Y - μ = Y'
        simp only [inner_smul_left, inner_sub_right, inner_smul_right, conj_trivial]
        rw [real_inner_comm (G μ) δ]
        ring
      rw [b8]
      linarith
  have hsum := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, ← sum_inner, hμ, inner_zero_left, ← sum_mul] at hsum
  have := mul_le_mul_of_nonneg_right hσ (sq_nonneg ‖Y - μ‖)
  linarith

/-- A block law seen from the objective: energy and output for each start. -/
structure Block (F : V → ℝ) (G : V → V) (eng : V → Draw → ℝ) (out : V → Draw → V)
    (L : WLaw) (a d t c : ℝ) : Prop where
  nonneg : ∀ e ∈ L, 0 ≤ e.1
  total : ex L (fun _ => 1) = 1
  lab : ∀ s y, 0 ≤ ex L fun e => lab F G a d t c s (eng s e) (out s e) y
  cmp : ∀ s y, 0 ≤ ex L fun e => cmp F a s (eng s e) (out s e) y

section Full
variable (F : V → ℝ) (G : V → V) (eng : V → Draw → ℝ) (out : V → Draw → V) (D : Geo) (T : ℕ → WLaw)
  (t c : ℝ) (x Y : V)

/-- The parent inequality for given draws of the calls `0, …, n-1`, averaged over last calls. -/
noncomputable def full (ω : Draws) : ℝ :=
  let z := nd D.par D.h G out x ω
  let s := st D.par D.h G out x ω
  let f := fun k => F (z k)
  let v : Atom → V := fun a => match a with
    | .z k => z k
    | .g k => G (z k)
    | .y => Y
  (∑ k ∈ range D.n, D.w k * eng (s k) (ω k))
  + (∑ k ∈ Ico 1 D.n, D.w k * br f v (D.h k) (D.par k))
  + (∑ i ∈ range D.n, (D.q i * br f v (D.H i) i + D.r i * br f v (D.L i) i))
  + (∑ i ∈ range D.n, D.q i * ex (T i) fun e =>
      let s' := z i - D.H i • G (z i)
      eng s' e - 2 * D.y i * F (out s' e) - D.l i * ‖G (out s' e)‖ ^ 2
        + t * cmp F (D.b i) s' (eng s' e) (out s' e) Y + c * ‖out s' e - Y‖ ^ 2)
  + t * ((∑ k ∈ range D.n, D.w k * cmp F (D.a k) (s k) (eng (s k) (ω k)) (z k) Y)
      + (∑ k ∈ Ico 1 D.n, D.w k * (2 * D.h k * gap f v (D.par k) (F Y) Y))
      + ∑ i ∈ range D.n, 2 * (D.q i * D.H i + D.r i * D.L i) * gap f v i (F Y) Y)

/-- What is left for the first call. -/
noncomputable def first (γ : ℝ) (e : Draw) : ℝ :=
  eng x e - 2 * D.a 0 * F (out x e) - γ * ‖G (out x e)‖ ^ 2
    + t * cmp F (D.a 0) x (eng x e) (out x e) Y

end Full

/-! ### Averaging over the earlier calls -/

theorem jointv_sub {W : Type*} [AddCommGroup W] [Module ℝ W] (C : ℕ → WLaw) (ks : List ℕ)
    (Φ Ψ : Draws → W) (ω : Draws) :
    jointv C ks (fun ω => Φ ω - Ψ ω) ω = jointv C ks Φ ω - jointv C ks Ψ ω := by
  induction ks generalizing ω with
  | nil => rfl
  | cons k ks ih => simp only [jointv_cons, avgv, ih, exv_sub]

theorem sum_Ico_list (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Ico 1 n, f k = ((List.range' 1 (n - 1)).map f).sum := rfl

section Core
variable {F : V → ℝ} {G : V → V} {eng : V → Draw → ℝ} {out : V → Draw → V} {D : Geo}
  {m : Mult} {Q : (Atom → V) → ℝ} {κ : ℕ → ℝ} {t c : ℝ} {d t' c' db tb cb : ℕ → ℝ}

/-- Coordinates relative to the center `μ`. -/
noncomputable def rel (G : V → V) (out : V → Draw → V) (D : Geo) (x Y : V) (μ : Draws → V)
    (ω : Draws) : Atom → V
  | .z k => nd D.par D.h G out x ω k - μ ω
  | .g k => G (nd D.par D.h G out x ω k)
  | .y => Y - μ ω

/-- The terms of an earlier call. -/
noncomputable def own (F : V → ℝ) (G : V → V) (eng : V → Draw → ℝ) (out : V → Draw → V) (D : Geo)
    (m : Mult) (x : V) (k : ℕ) (ω : Draws) : ℝ :=
  let z := nd D.par D.h G out x ω k
  let s := st D.par D.h G out x ω k
  m.pi k * (eng s (ω k) - 2 * D.a k * F z) - m.γ k * ‖G z‖ ^ 2
    + m.u k * (2 * D.a k * F z + ‖s - z‖ ^ 2 - eng s (ω k))

/-- Comparison of call `k` with a point. -/
noncomputable def ccmp (F : V → ℝ) (G : V → V) (eng : V → Draw → ℝ) (out : V → Draw → V) (D : Geo)
    (x : V) (k : ℕ) (ω : Draws) (p : V) : ℝ :=
  cmp F (D.a k) (st D.par D.h G out x ω k) (eng (st D.par D.h G out x ω k) (ω k))
    (nd D.par D.h G out x ω k) p

/-- The center: weighted mean of the mean outputs of the last calls. -/
noncomputable def ctr (G : V → V) (out : V → Draw → V) (D : Geo) (m : Mult) (T : ℕ → WLaw) (x : V)
    (ω : Draws) : V :=
  (∑ i ∈ range D.n, D.q i * m.A₀ i)⁻¹ • ∑ i ∈ range D.n, (D.q i * m.A₀ i) •
    exv (T i) fun e => out (nd D.par D.h G out x ω i - D.H i • G (nd D.par D.h G out x ω i)) e

theorem core_pointwise (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y) (hD : D.Ok) (hc : Cert V D m Q κ)
    (hT : Transfer V D m κ t c d t' c' db tb cb) (T : ℕ → WLaw)
    (hTB : ∀ i < D.n, Block F G eng out (T i) (D.b i) (db i) (tb i) (cb i)) (x Y : V)
    (ω : Draws) :
    first F G eng out D t x Y (m.γ 0) (ω 0) + (Q (rel G out D x Y (ctr G out D m T x) ω)
      + ((List.range' 1 (D.n - 1)).map fun k => own F G eng out D m x k ω).sum)
      + (m.U.map fun c => c.2.2 * ccmp F G eng out D x c.1 ω (nd D.par D.h G out x ω c.2.1)).sum
      + ((List.range' 1 (D.n - 1)).map fun k => (m.ν k + (t - m.t₀) * D.w k)
          * ccmp F G eng out D x k ω Y).sum
      ≤ full F G eng out D T t c x Y ω := by
  set μ := ctr G out D m T x ω with hμ
  set z := nd D.par D.h G out x ω with hz
  set s := st D.par D.h G out x ω with hs
  have hW : 0 < ∑ i ∈ range D.n, D.q i * m.A₀ i := by
    obtain ⟨χ, _, hA⟩ := hT.center
    refine sum_pos' (fun i hi => mul_nonneg (hD.q0 i (mem_range.1 hi))
      (hA i (mem_range.1 hi)).2.le) ?_
    by_contra hn
    push Not at hn
    have : ∑ i ∈ range D.n, D.q i ≤ 0 := sum_nonpos fun i hi => by
      have h1 := hn i hi
      have h2 := (hA i (mem_range.1 hi)).2
      by_contra h3
      exact absurd (mul_pos (not_le.1 h3) h2) (not_lt.2 h1)
    exact absurd hT.mass (not_lt.2 this)
  have hcen : ∑ i ∈ range D.n, (D.q i * m.A₀ i) • (exv (T i)
      (fun e => out (z i - D.H i • G (z i)) e) - μ) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    rw [hμ, ctr, smul_smul, mul_inv_cancel₀ hW.ne', one_smul, sub_self]
  have h1 := term_sum hF hD hT T (fun i e => eng (z i - D.H i • G (z i)) e)
    (fun i e => out (z i - D.H i • G (z i)) e) (fun i => z i - D.H i • G (z i))
    (fun i hi => (hTB i hi).nonneg) (fun i hi => (hTB i hi).total)
    (fun i hi => (hTB i hi).lab _) (fun i hi => (hTB i hi).cmp _) (z (D.n - 1)) Y μ hcen
  -- the certificate in relative coordinates
  have h2 := hc.main (fun k => eng (s k) (ω k)) (fun k => F (z k)) (F Y) (F μ)
    (rel G out D x Y (ctr G out D m T x) ω)
  have hst : ∀ k, 1 ≤ k → k < D.n → s k = z (D.par k) - D.h k • G (z (D.par k)) :=
    fun k h1 h2 => st_eq _ _ _ _ _ _ (hD.par_lt k h1 h2)
  have hsub : ∀ a b : V, a - μ - (b - μ) = a - b := fun a b => by abel
  have hcv : ∀ k, 1 ≤ k → k < D.n → ∀ fp p, cv D (fun k => eng (s k) (ω k))
      (rel G out D x Y (ctr G out D m T x) ω) k fp (p - μ)
      = 2 * D.a k * fp + ‖s k - p‖ ^ 2 - ‖z k - p‖ ^ 2 - eng (s k) (ω k) := by
    intro k h1 h2 fp p
    have : sv D (rel G out D x Y (ctr G out D m T x) ω) k = s k - μ := by
      rw [hst k h1 h2]; simp only [sv, rel, ← hz, ← hμ]; abel
    simp only [cv, this, rel, ← hz, ← hμ, hsub]
  have hgap : ∀ i fp p, gap (fun k => F (z k)) (rel G out D x Y (ctr G out D m T x) ω) i fp (p - μ)
      = fp - F (z i) - ⟪G (z i), p - z i⟫ := by
    intro i fp p; simp only [gap, rel, ← hz, ← hμ, hsub]
  have hgn : ∀ i p, 0 ≤ F p - F (z i) - ⟪G (z i), p - z i⟫ := fun i p => by
    linarith [hF (z i) p]
  -- pieces of the paid side
  have p1 : ∀ k ∈ Ico 1 D.n, m.pi k * (eng (s k) (ω k) - 2 * D.a k * F (z k))
      - m.γ k * ‖rel G out D x Y (ctr G out D m T x) ω (.g k)‖ ^ 2
      + m.u k * (2 * D.a k * F (z k) + ‖sv D (rel G out D x Y (ctr G out D m T x) ω) k
        - rel G out D x Y (ctr G out D m T x) ω (.z k)‖ ^ 2 - eng (s k) (ω k))
      = own F G eng out D m x k ω := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Ico.1 hk
    have : sv D (rel G out D x Y (ctr G out D m T x) ω) k = s k - μ := by
      rw [hst k h1 h2]; simp only [sv, rel, ← hz, ← hμ]; abel
    simp only [this, own, rel, ← hz, ← hμ, ← hs, hsub]
  have p2 : (m.U.map fun c => c.2.2 * cv D (fun k => eng (s k) (ω k))
        (rel G out D x Y (ctr G out D m T x) ω) c.1 (F (z c.2.1))
        (rel G out D x Y (ctr G out D m T x) ω (.z c.2.1))).sum
      = (m.U.map fun c => c.2.2 * ccmp F G eng out D x c.1 ω (z c.2.1)).sum := by
    refine congrArg List.sum (List.map_congr_left fun c hc' => ?_)
    obtain ⟨_, u1, u2, _⟩ := hc.Upos c hc'
    rw [show rel G out D x Y (ctr G out D m T x) ω (.z c.2.1) = z c.2.1 - μ from rfl,
      hcv _ u1 u2]
    rfl
  have p3 : 0 ≤ (m.C.map fun c => c.2.2 * gap (fun k => F (z k))
      (rel G out D x Y (ctr G out D m T x) ω) c.2.1 (F (z c.1))
      (rel G out D x Y (ctr G out D m T x) ω (.z c.1))).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hy
    rw [show rel G out D x Y (ctr G out D m T x) ω (.z c.1) = z c.1 - μ from rfl, hgap]
    exact mul_nonneg (hc.Cpos c hc') (hgn _ _)
  have p4 : 0 ≤ ∑ i ∈ range D.n, m.Cm i * gap (fun k => F (z k))
      (rel G out D x Y (ctr G out D m T x) ω) i (F μ) 0 := by
    refine sum_nonneg fun i hi => mul_nonneg (hc.Cmpos i (mem_range.1 hi)) ?_
    have := hgap i (F μ) μ
    rw [sub_self] at this
    rw [this]; exact hgn _ _
  have hy : rel G out D x Y (ctr G out D m T x) ω .y = Y - μ := rfl
  have p5 : 0 ≤ ∑ i ∈ range D.n, m.η i * gap (fun k => F (z k))
      (rel G out D x Y (ctr G out D m T x) ω) i (F Y)
        (rel G out D x Y (ctr G out D m T x) ω .y) := by
    refine sum_nonneg fun i hi => mul_nonneg (hc.ηpos i (mem_range.1 hi)) ?_
    rw [hy, hgap]; exact hgn _ _
  -- the remaining part of the external comparison
  have p6 : 0 ≤ (t - m.t₀) * ((∑ k ∈ Ico 1 D.n, D.w k * (2 * D.h k
        * (F Y - F (z (D.par k)) - ⟪G (z (D.par k)), Y - z (D.par k)⟫)))
      + ∑ i ∈ range D.n, 2 * (D.q i * D.H i + D.r i * D.L i)
        * (F Y - F (z i) - ⟪G (z i), Y - z i⟫)) := by
    refine mul_nonneg (sub_nonneg.2 hT.t₀0) (add_nonneg (sum_nonneg fun k hk => ?_)
      (sum_nonneg fun i hi => ?_))
    · have := (mem_Ico.1 hk).2
      exact mul_nonneg (hD.w0 k this) (mul_nonneg (mul_nonneg zero_le_two (hD.h0 k this)) (hgn _ _))
    · have := mem_range.1 hi
      exact mul_nonneg (mul_nonneg zero_le_two (add_nonneg
        (mul_nonneg (hD.q0 i this) (hD.H0 i this)) (mul_nonneg (hD.r0 i this) (hD.L0 i this))))
        (hgn _ _)
  have p7 : ∑ k ∈ Ico 1 D.n, D.w k * (cv D (fun k => eng (s k) (ω k))
        (rel G out D x Y (ctr G out D m T x) ω) k (F Y) (Y - μ)
        + 2 * D.h k * gap (fun k => F (z k)) (rel G out D x Y (ctr G out D m T x) ω) (D.par k)
          (F Y) (Y - μ))
      = (∑ k ∈ Ico 1 D.n, D.w k * ccmp F G eng out D x k ω Y)
        + ∑ k ∈ Ico 1 D.n, D.w k * (2 * D.h k
          * (F Y - F (z (D.par k)) - ⟪G (z (D.par k)), Y - z (D.par k)⟫)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hk
    rw [hcv k h1 h2, hgap]
    simp only [ccmp, cmp, ← hz, ← hs]; ring
  have p8 : ∑ k ∈ Ico 1 D.n, m.ν k * cv D (fun k => eng (s k) (ω k))
        (rel G out D x Y (ctr G out D m T x) ω) k (F Y) (Y - μ)
      = ∑ k ∈ Ico 1 D.n, m.ν k * ccmp F G eng out D x k ω Y := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hk
    rw [hcv k h1 h2]
    simp only [ccmp, cmp, ← hz, ← hs]
  have r0 : ∀ g : ℕ → ℝ, ∑ k ∈ range D.n, g k = g 0 + ∑ k ∈ Ico 1 D.n, g k := by
    intro g; rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hD.n0]
  have hx0 : s 0 = x := by rw [hs, st, dite_eq_right (by omega)]
  have hz0 : z 0 = out x (ω 0) := by rw [hz, nd, ← hs, hx0]
  have p9 : ((List.range' 1 (D.n - 1)).map fun k => (m.ν k + (t - m.t₀) * D.w k)
        * ccmp F G eng out D x k ω Y).sum
      = (∑ k ∈ Ico 1 D.n, m.ν k * ccmp F G eng out D x k ω Y)
        + (t - m.t₀) * ∑ k ∈ Ico 1 D.n, D.w k * ccmp F G eng out D x k ω Y := by
    rw [← sum_Ico_list, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [lhs, rhs, hy, p2, p7, p8, sum_congr rfl p1] at h2
  simp only [hgap] at h2 p5
  rw [hy] at p5
  simp only [hgap] at p5
  rw [p9, ← sum_Ico_list]
  simp only [full, first, ← hz, ← hs]
  rw [r0 fun k => D.w k * eng (s k) (ω k), r0 fun k => D.w k * cmp F (D.a k) (s k)
    (eng (s k) (ω k)) (z k) Y, hD.w_root, hx0, ← hz0]
  have q1 : ∑ k ∈ Ico 1 D.n, D.w k * (eng (s k) (ω k) + br (fun k => F (z k))
        (rel G out D x Y (ctr G out D m T x) ω) (D.h k) (D.par k))
      = (∑ k ∈ Ico 1 D.n, D.w k * eng (s k) (ω k)) + ∑ k ∈ Ico 1 D.n, D.w k *
        (2 * D.h k * F (z (D.par k)) - D.h k ^ 2 * ‖G (z (D.par k))‖ ^ 2) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by simp only [br, rel, ← hz]; ring
  have q2 : ∀ i, rel G out D x Y (ctr G out D m T x) ω (.z i) = z i - μ := fun _ => rfl
  have q3 : ∀ i, rel G out D x Y (ctr G out D m T x) ω (.g i) = G (z i) := fun _ => rfl
  rw [q1] at h2
  have q4 : ∀ i, z i - μ - D.H i • G (z i) - (z (D.n - 1) - μ)
      = z i - D.H i • G (z i) - z (D.n - 1) := fun i => by abel
  have q5 : ∀ i, z i - μ - D.H i • G (z i) = z i - D.H i • G (z i) - μ := fun i => by abel
  simp only [br, q2, q3, q5, hsub] at h2 p3 p4 ⊢
  simp only [gap, cmp, ccmp, ← hz, ← hs] at h1 h2 p6 p5 p4 p3 ⊢
  linarith

/-- **Soundness.** For every draw of the first call, the parent inequality averaged over all other
calls is at least what is asked of the first call. -/
theorem core (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y) (hD : D.Ok) (hc : Cert V D m Q κ)
    (hT : Transfer V D m κ t c d t' c' db tb cb) (C T : ℕ → WLaw)
    (hCB : ∀ k, 1 ≤ k → k < D.n → Block F G eng out (C k) (D.a k) (d k) (t' k) (c' k))
    (hTB : ∀ i < D.n, Block F G eng out (T i) (D.b i) (db i) (tb i) (cb i)) (x Y : V)
    (ω : Draws) :
    first F G eng out D t x Y (m.γ 0) (ω 0)
      ≤ joint C (List.range' 1 (D.n - 1)) (full F G eng out D T t c x Y) ω := by
  set ks := List.range' 1 (D.n - 1) with hks
  have mem : ∀ {k}, k ∈ ks → 1 ≤ k ∧ k < D.n := fun hk => by
    rw [hks, List.mem_range'_1] at hk; omega
  have nod : ks.Nodup := List.nodup_range'
  have h0 : ∀ k ∈ ks, ∀ a ∈ C k, 0 ≤ a.1 := fun k hk =>
    (hCB k (mem hk).1 (mem hk).2).nonneg
  have h1 : ∀ k ∈ ks, ex (C k) (fun _ => 1) = 1 := fun k hk =>
    (hCB k (mem hk).1 (mem hk).2).total
  have hmono := joint_mono_all h0
    (fun ω => core_pointwise hF hD hc hT T hTB x Y ω) ω
  refine le_trans ?_ hmono
  -- split the average of the left side
  have e0 : joint C ks (fun ω => first F G eng out D t x Y (m.γ 0) (ω 0))
      = fun ω => first F G eng out D t x Y (m.γ 0) (ω 0) := joint_drop h1 fun k hk ω d => by
    rw [Function.update_of_ne]; have := (mem hk).1; omega
  simp only [joint_add, joint_sum, joint_mul]
  rw [e0]
  -- comparison terms
  have hcmp : ∀ k ∈ ks, ∀ p : Draws → V, (∀ ω d, p (Function.update ω k d) = p ω) →
      0 ≤ joint C ks (fun ω => ccmp F G eng out D x k ω (p ω)) ω := by
    intro k hk p hp
    refine joint_nonneg_all h0 hk nod (fun ω => ?_) ω
    have := (hCB k (mem hk).1 (mem hk).2).cmp (st D.par D.h G out x ω k) (p ω)
    refine this.trans (le_of_eq (ex_congr fun a _ => ?_))
    simp only [ccmp, nd, st_self, Function.update_self, hp]
  have g1 : 0 ≤ (m.U.map fun c => c.2.2 * joint C ks (fun ω =>
      ccmp F G eng out D x c.1 ω (nd D.par D.h G out x ω c.2.1)) ω).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hy
    obtain ⟨u0, u1, u2, _, u4⟩ := hc.Upos c hc'
    refine mul_nonneg u0 (hcmp c.1 (by rw [hks, List.mem_range'_1]; omega) _ fun ω d => ?_)
    exact (nd_indep D.h G out x ω c.1 d c.2.1 u4).2
  have g2 : 0 ≤ (ks.map fun k => (m.ν k + (t - m.t₀) * D.w k)
      * joint C ks (fun ω => ccmp F G eng out D x k ω Y) ω).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    refine mul_nonneg (add_nonneg (hc.νpos k (mem hk).1 (mem hk).2)
      (mul_nonneg (sub_nonneg.2 hT.t₀0) (hD.w0 k (mem hk).2))) (hcmp k hk (fun _ => Y) ?_)
    intro _ _; rfl
  -- the quadratic form and the own terms
  have g3 : 0 ≤ joint C ks (fun ω => Q (rel G out D x Y (ctr G out D m T x) ω)
      + (ks.map fun k => own F G eng out D m x k ω).sum) ω := by
    have hlt : ∀ (k : ℕ) (js : List ℕ), (k :: js) <:+ ks → k ∈ ks ∧ ∀ j ∈ js, j ∈ ks ∧ k < j := by
      intro k js hs
      have hp : (k :: js).Pairwise (· < ·) := (List.pairwise_lt_range').sublist hs.sublist
      exact ⟨hs.subset (by simp), fun j hj => ⟨hs.subset (by simp [hj]),
        (List.pairwise_cons.1 hp).1 j hj⟩⟩
    refine le_trans (hc.psd _) (joint_quad hc.quad (rel G out D x Y (ctr G out D m T x))
      (own F G eng out D m x) ks nod h0 h1 ?_ ?_ ω)
    · intro k js hs j hj ω d
      have hkj := ((hlt k js hs).2 j hj).2
      have hi := nd_indep (par := D.par) D.h G out x ω j d k fun hd => by have := hd.le; omega
      simp only [own, hi.1, hi.2, Function.update_of_ne (by omega : k ≠ j)]
    · intro k js hs ω
      obtain ⟨hk, hjs⟩ := hlt k js hs
      obtain ⟨k1, k2⟩ := mem hk
      set s := st D.par D.h G out x ω k with hsdef
      set R := rel G out D x Y (ctr G out D m T x) with hR
      have h1js : ∀ j ∈ js, ex (C j) (fun _ => 1) = 1 := fun j hj => h1 j (hjs j hj).1
      have hnk : ∀ d, nd D.par D.h G out x (Function.update ω k d) k = out s d := fun d => by
        rw [nd, st_self, Function.update_self]
      -- increments of functions that do not see node `k`
      have inv : ∀ Φ : Draws → V, (∀ ω d, Φ (Function.update ω k d) = Φ ω) → ∀ d,
          jointv C js Φ (Function.update ω k d) - jointv C (k :: js) Φ ω = 0 := by
        intro Φ hΦ d
        have : ∀ d, jointv C js Φ (Function.update ω k d) = jointv C js Φ ω :=
          fun d => jointv_indep hΦ ω d
        rw [jointv_cons, avgv]
        simp only [this]
        rw [exv_const (h1 k hk), sub_self]
      have diffz : ∀ j d, (jointv C js R (Function.update ω k d) - jointv C (k :: js) R ω) (.z j)
          - (jointv C js R (Function.update ω k d) - jointv C (k :: js) R ω) .y
          = jointv C js (fun ω => nd D.par D.h G out x ω j - Y) (Function.update ω k d)
            - jointv C (k :: js) (fun ω => nd D.par D.h G out x ω j - Y) ω := by
        intro j d
        have e : (fun ω => nd D.par D.h G out x ω j - Y) = fun ω => R ω (.z j) - R ω .y := by
          funext ω; simp only [hR, rel]; abel
        rw [e]
        simp only [Pi.sub_apply, jointv_apply, jointv_sub]
        abel
      have hown : ∀ d, nd D.par D.h G out x (Function.update ω k d) k - Y
          - exv (C k) (fun d => out s d - Y) = out s d - exv (C k) (out s) := by
        intro d
        rw [hnk, exv_sub, exv_const (h1 k hk)]; abel
      have hincr : ∀ d, κ k * ‖out s d - exv (C k) (out s)‖ ^ 2
          ≤ Q (jointv C js R (Function.update ω k d) - jointv C (k :: js) R ω) := by
        intro d
        have h := hc.sub k k1 k2 (jointv C js R (Function.update ω k d) - jointv C (k :: js) R ω)
          fun j hj hnd => ⟨?_, ?_⟩
        · rw [diffz k d] at h
          have hd : jointv C js (fun ω => nd D.par D.h G out x ω k - Y)
              = fun ω => nd D.par D.h G out x ω k - Y := jointv_drop h1js fun j hj ω d => by
            rw [(nd_indep D.h G out x ω j d k fun hd => by
              have := hd.le; have := (hjs j hj).2; omega).2]
          rw [jointv_cons, hd] at h
          simp only [avgv, hnk] at h
          have := hown d
          rw [hnk] at this
          rwa [this] at h
        · rw [← sub_eq_zero, diffz j d]
          exact inv _ (fun ω d => by rw [(nd_indep D.h G out x ω k d j hnd).2]) d
        · simp only [Pi.sub_apply, jointv_apply]
          exact inv (fun ω => R ω (.g j)) (fun ω d => by
            simp only [hR, rel, (nd_indep D.h G out x ω k d j hnd).2]) d
      have hB := hCB k k1 k2
      have h := node_bound hF (hD.a0 k k2) (hc.pipos k k1 k2) (hc.upos k k1 k2) (hT.grad k k1 k2)
        (hT.early_t k k1 k2) (hT.early_c k k1 k2) hB.nonneg hB.total s (eng s) (out s) (hB.lab s)
        (hB.cmp s)
      refine h.trans (ex_le hB.nonneg fun d => ?_)
      have := hincr d
      simp only [own, hnk, st_self, Function.update_self, ← hsdef]
      linarith
  simp only [joint_add, joint_sum] at g3
  linarith

end Core

end Rec
