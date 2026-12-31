import LeanCertificates.Upper.Build

/-!
# Valid laws and the law of a rule with retries

A family has two members, indexed by the continuation that a paired head returns. An ordinary law
uses the first member only.
-/

open scoped RealInnerProductSpace Gradient
open Finset GD

namespace Rec

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- What the parent asks of one schedule. -/
def pf (F : E → ℝ) (G : E → E) (y l t c : ℝ) (s : E) (En : ℝ) (Z Y : E) : ℝ :=
  En - 2 * y * F Z - l * ‖G Z‖ ^ 2 + t * cmp F y s En Z Y + c * ‖Z - Y‖ ^ 2

end

/-- The guarantee of a law of nominal size `S`, allowance `d` and label `(t, c)`. -/
structure Valid (S d t c : ℝ) (L : WLaw) : Prop where
  str : Str L
  total : ex L (fun _ => 1) = 1
  mean : ex L (fun e => e.1.sum) = S
  lab : ∀ (m : ℕ) (f : Eu m → ℝ) (xs : Eu m), SmoothConvex f xs → ∀ s y : Eu m,
    0 ≤ ex L fun e => lab f (∇ f) S d t c s (energy f (∇ f) s e.1) (run (∇ f) s e.1) y

/-- The same for a family. The member `j` is asked for size `y j` and gradient `l j`. -/
structure Fam (S : ℝ) (y l : Fin 2 → ℝ) (t c : ℝ) (P : Fin 2 → WLaw) : Prop where
  str : ∀ j, Str (P j)
  total : ∑ j, ex (P j) (fun _ => 1) = 1
  mean : ∑ j, ex (P j) (fun e => e.1.sum) = S * ∑ j, y j * ex (P j) fun _ => 1
  lab : ∀ (m : ℕ) (f : Eu m → ℝ) (xs : Eu m), SmoothConvex f xs → ∀ s Y : Eu m,
    0 ≤ ∑ j, ex (P j) fun e => pf (sF f S) (sG (∇ f) S) (y j) (l j) t c s (sE f (∇ f) s e)
      (sO (∇ f) s e) Y

theorem Str.cmp_nonneg {L : WLaw} (h : Str L) {S : ℝ} (hm : ex L (fun e => e.1.sum) = S * ex L fun _ => 1)
    {m : ℕ} {f : Eu m → ℝ} {xs : Eu m} (Hf : SmoothConvex f xs) (s y : Eu m) :
    0 ≤ ex L fun e => cmp f S s (energy f (∇ f) s e.1) (run (∇ f) s e.1) y := by
  have h1 := ex_mono (L := L) (φ := fun e => 2 * f y * (S - e.1.sum))
    (ψ := fun e => cmp f S s (energy f (∇ f) s e.1) (run (∇ f) s e.1) y) h.nonneg fun a ha => by
      have := upper_nonneg f (∇ f) Hf.support y a.2.1 (h.steps a ha) s
      simp only [cmp]; linarith
  refine le_trans (le_of_eq ?_) h1
  rw [ex_mul, ex_sub, ex_const, hm]; ring

theorem sF_support {m : ℕ} {f : Eu m → ℝ} {xs : Eu m} (Hf : SmoothConvex f xs) {S : ℝ}
    (hS : 0 ≤ S) (x y : Eu m) : sF f S x + ⟪sG (∇ f) S x, y - x⟫ ≤ sF f S y := by
  have := mul_le_mul_of_nonneg_left (Hf.support x y) hS
  simp only [sF, sG, inner_smul_left, conj_trivial]; linarith

theorem Valid.block {S a d t c : ℝ} {L : WLaw} (h : Valid (a * S) d t c L) {m : ℕ}
    {f : Eu m → ℝ} {xs : Eu m} (Hf : SmoothConvex f xs) :
    Block (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) L a d t c where
  nonneg := h.str.nonneg
  total := h.total
  lab := fun s y => by
    refine (h.lab m f xs Hf s y).trans (le_of_eq (congrArg _ (funext fun e => ?_)))
    simp only [Rec.lab, Rec.cmp, sF, sG, sE, sO, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  cmp := fun s y => by
    refine (h.str.cmp_nonneg (S := a * S) (by rw [h.mean, h.total, mul_one]) Hf s y).trans
      (le_of_eq (congrArg _ (funext fun e => ?_)))
    simp only [Rec.cmp, sF, sE, sO]; ring

/-- Members of the law of a rule: stop `i` returns `j` with probability `ρ i j`; after a retry the
law `P j` is used. -/
def step (D : Geo) (S : ℝ) (C T : ℕ → WLaw) (ρ : ℕ → Fin 2 → ℝ) (P : Fin 2 → WLaw) (j : Fin 2) :
    WLaw :=
  build D S C (fun i => D.q i * ρ i j) D.H T ++ build D S C D.r D.L fun _ => P j

/-- Balance equations of a rule. -/
structure Bal (D : Geo) (ρ : ℕ → Fin 2 → ℝ) (y l : Fin 2 → ℝ) : Prop where
  visits : ∀ k < D.n, D.w k = (D.q k + D.r k) + ∑ j ∈ Ico 1 D.n, if D.par j = k then D.w j else 0
  size : (∑ k ∈ range D.n, D.w k * D.a k) + (∑ k ∈ Ico 1 D.n, D.w k * D.h k)
    + ∑ i ∈ range D.n, (D.q i * (D.H i + D.b i - D.y i) + D.r i * D.L i) = 0
  one : ∑ i ∈ range D.n, (D.q i + D.r i) = 1
  ρ0 : ∀ i < D.n, ∀ j, 0 ≤ ρ i j
  ρ1 : ∀ i < D.n, ∑ j, ρ i j = 1
  y_eq : ∀ i < D.n, D.y i = ∑ j, ρ i j * y j
  l_eq : ∀ i < D.n, D.l i = ∑ j, ρ i j * l j

theorem r0 {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ) :
    ∑ k ∈ range n, g k = g 0 + ∑ k ∈ Ico 1 n, g k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]

theorem ex_shift {L : WLaw} (φ : Draw → ℝ) (k : ℝ) :
    ex L (fun e => k + φ e) = k * ex L (fun _ => 1) + ex L φ := by rw [ex_add, ex_const]

section Words
variable {m : ℕ} {f : Eu m → ℝ} {xs : Eu m} {D : Geo} {ρ : ℕ → Fin 2 → ℝ} {y l : Fin 2 → ℝ}

/-- One word: everything before the last call, plus the last call. -/
theorem word_id (S : ℝ) (hD : D.Ok) (x Y : Eu m) (ω : Draws) (i : ℕ) (hi : i < D.n)
    (y l t c b H : ℝ) (e : Draw) :
    let z := nd D.par D.h (sG (∇ f) S) (sO (∇ f)) x ω i
    let s := z - H • sG (∇ f) S z
    let pre := energy f (∇ f) x (path D.par D.h S ω i).1
    pf (sF f S) (sG (∇ f) S) y l t c x
        (sE f (∇ f) x ((path D.par D.h S ω i).1 ++ S * H :: e.1, (path D.par D.h S ω i).2 + e.2))
        (sO (∇ f) x ((path D.par D.h S ω i).1 ++ S * H :: e.1, (path D.par D.h S ω i).2 + e.2)) Y
      = (pre + (2 * H * sF f S z - H ^ 2 * ‖sG (∇ f) S z‖ ^ 2)
          + t * (‖x - Y‖ ^ 2 - ‖z - Y‖ ^ 2 - pre
            + 2 * H * (sF f S Y - sF f S z - ⟪sG (∇ f) S z, Y - z⟫)
            + 2 * (y - b - H) * sF f S Y))
        + (sE f (∇ f) s e - 2 * y * sF f S (sO (∇ f) s e) - l * ‖sG (∇ f) S (sO (∇ f) s e)‖ ^ 2
          + t * cmp (sF f S) b s (sE f (∇ f) s e) (sO (∇ f) s e) Y + c * ‖sO (∇ f) s e - Y‖ ^ 2) := by
  intro z s pre
  have hz : run (∇ f) x (path D.par D.h S ω i).1 = z := run_path (∇ f) D S x hD ω i hi
  have hs : z - (S * H) • ∇ f z = s := by simp only [s, sG, smul_smul, mul_comm]
  have hE : sE f (∇ f) x ((path D.par D.h S ω i).1 ++ S * H :: e.1, (path D.par D.h S ω i).2 + e.2)
      = pre + (2 * H * sF f S z - H ^ 2 * ‖sG (∇ f) S z‖ ^ 2) + sE f (∇ f) s e := by
    simp only [sE, energy_append, hz, energy, hs, sF, sG, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  have hO : sO (∇ f) x ((path D.par D.h S ω i).1 ++ S * H :: e.1, (path D.par D.h S ω i).2 + e.2)
      = sO (∇ f) s e := by simp only [sO, run_append, hz, run, hs]
  have hn : ‖s - Y‖ ^ 2 = ‖z - Y‖ ^ 2 + 2 * H * ⟪sG (∇ f) S z, Y - z⟫
      + H ^ 2 * ‖sG (∇ f) S z‖ ^ 2 := by
    rw [show s - Y = (z - Y) - H • sG (∇ f) S z by simp only [s]; abel, norm_sub_sq_real,
      inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm,
      ← neg_sub Y z, inner_neg_right, norm_neg]
    ring
  rw [hE, hO]
  simp only [pf, cmp, hn]
  ring

theorem words_sum {S : ℝ} (hD : D.Ok) (hb : Bal D ρ y l) (T : ℕ → WLaw)
    (hT : ∀ i < D.n, ex (T i) (fun _ => 1) = 1) (P : Fin 2 → WLaw)
    (hP : ∑ j, ex (P j) (fun _ => 1) = 1) (t c : ℝ) (x Y : Eu m) (ω : Draws) :
    let w := fun (H : ℕ → ℝ) (i : ℕ) (e : Draw) =>
      ((path D.par D.h S ω i).1 ++ S * H i :: e.1, (path D.par D.h S ω i).2 + e.2)
    let φ := fun (j : Fin 2) (s : Eu m) (e : Draw) => pf (sF f S) (sG (∇ f) S) (y j) (l j) t c s
      (sE f (∇ f) s e) (sO (∇ f) s e) Y
    (∑ j, ((∑ i ∈ range D.n, D.q i * ρ i j * ex (T i) fun e => φ j x (w D.H i e))
        + ∑ i ∈ range D.n, D.r i * ex (P j) fun e => φ j x (w D.L i e)))
      = full (sF f S) (sG (∇ f) S) (sE f (∇ f)) (sO (∇ f)) D T t c x Y ω
        + ∑ i ∈ range D.n, D.r i * ∑ j, ex (P j) fun e => φ j
          (nd D.par D.h (sG (∇ f) S) (sO (∇ f)) x ω i
            - D.L i • sG (∇ f) S (nd D.par D.h (sG (∇ f) S) (sO (∇ f)) x ω i)) e := by
  intro w φ
  set F := sF f S with hF
  set G := sG (∇ f) S with hG
  set z := nd D.par D.h G (sO (∇ f)) x ω with hz
  set s := st D.par D.h G (sO (∇ f)) x ω with hs
  set pre := fun i => energy f (∇ f) x (path D.par D.h S ω i).1 with hpre
  set gp := fun i => F Y - F (z i) - ⟪G (z i), Y - z i⟫ with hgp
  set Pc := fun i => ‖x - Y‖ ^ 2 - ‖z i - Y‖ ^ 2 - pre i with hPc
  -- stops
  have h1 : ∀ i ∈ range D.n, ∑ j, D.q i * ρ i j * ex (T i) (fun e => φ j x (w D.H i e))
      = D.q i * (pre i + (2 * D.H i * F (z i) - D.H i ^ 2 * ‖G (z i)‖ ^ 2)
          + t * (Pc i + 2 * D.H i * gp i + 2 * (D.y i - D.b i - D.H i) * F Y))
        + D.q i * ex (T i) fun e => sE f (∇ f) (z i - D.H i • G (z i)) e
          - 2 * D.y i * F (sO (∇ f) (z i - D.H i • G (z i)) e)
          - D.l i * ‖G (sO (∇ f) (z i - D.H i • G (z i)) e)‖ ^ 2
          + t * cmp F (D.b i) (z i - D.H i • G (z i)) (sE f (∇ f) (z i - D.H i • G (z i)) e)
            (sO (∇ f) (z i - D.H i • G (z i)) e) Y
          + c * ‖sO (∇ f) (z i - D.H i • G (z i)) e - Y‖ ^ 2 := by
    intro i hi
    have hi' := mem_range.1 hi
    have e1 : ∀ j, ex (T i) (fun e => φ j x (w D.H i e)) = _ := fun j => by
      simp only [φ, w]
      rw [show (fun e : Draw => _) = _ from funext fun e =>
        word_id S hD x Y ω i hi' (y j) (l j) t c (D.b i) (D.H i) e, ex_shift, hT i hi', mul_one]
    simp only [e1, ex_add, ex_sub, ex_mul]
    have a1 := hb.ρ1 i hi'; have a2 := hb.y_eq i hi'; have a3 := hb.l_eq i hi'
    simp only [Fin.sum_univ_two] at a1 a2 a3 ⊢
    rw [a2, a3]
    have a4 : ρ i 1 = 1 - ρ i 0 := by linarith
    rw [a4]
    simp only [hPc, hgp, hpre, ← hF, ← hG, ← hz]
    ring
  -- retries
  have h2 : ∀ i ∈ range D.n, ∑ j, D.r i * ex (P j) (fun e => φ j x (w D.L i e))
      = D.r i * (pre i + (2 * D.L i * F (z i) - D.L i ^ 2 * ‖G (z i)‖ ^ 2)
          + t * (Pc i + 2 * D.L i * gp i - 2 * D.L i * F Y))
        + D.r i * ∑ j, ex (P j) fun e => φ j (z i - D.L i • G (z i)) e := by
    intro i hi
    have hi' := mem_range.1 hi
    have e1 : ∀ j, ex (P j) (fun e => φ j x (w D.L i e)) = _ := fun j => by
      simp only [φ, w]
      rw [show (fun e : Draw => _) = _ from funext fun e =>
        word_id S hD x Y ω i hi' (y j) (l j) t c (y j) (D.L i) e, ex_shift]
    simp only [e1]
    simp only [Fin.sum_univ_two] at hP ⊢
    have a4 : ex (P 1) (fun _ => 1) = 1 - ex (P 0) (fun _ => 1) := by linarith
    rw [a4]
    simp only [φ, pf, hPc, hgp, hpre, ← hF, ← hG, ← hz]
    ring
  rw [sum_add_distrib, sum_comm, sum_congr rfl h1, sum_comm (s := univ), sum_congr rfl h2]
  -- paths
  have t1 := tree_sum hD.par_lt hD.n0 hb.visits pre
    (fun k => sE f (∇ f) (s k) (ω k) + if k = 0 then 0 else
      (2 * D.h k * F (z (D.par k)) - D.h k ^ 2 * ‖G (z (D.par k))‖ ^ 2)) (by
      have : s 0 = x := by rw [hs, st, dite_eq_right (by omega)]
      simp only [hpre, root_path D S hD, this, sE, ite_true, add_zero]) (fun k k1 k2 => by
      rw [ite_eq_right (by omega : ¬ k = 0)]
      simp only [hpre, energy_path f (∇ f) D S x hD ω k k1 k2, ← hF, ← hG, ← hz, ← hs])
  have t2 := tree_sum hD.par_lt hD.n0 hb.visits Pc
    (fun k => cmp F (D.a k) (s k) (sE f (∇ f) (s k) (ω k)) (z k) Y - 2 * D.a k * F Y
      + if k = 0 then 0 else (2 * D.h k * gp (D.par k) - 2 * D.h k * F Y)) (by
      have h0 : s 0 = x := by rw [hs, st, dite_eq_right (by omega)]
      simp only [hPc, hpre, root_path D S hD, h0, sE, ite_true, add_zero, cmp]; ring)
      (fun k k1 k2 => by
      have hst : s k = z (D.par k) - D.h k • G (z (D.par k)) :=
        st_eq _ _ _ _ _ _ (hD.par_lt k k1 k2)
      have hn : ‖s k - Y‖ ^ 2 = ‖z (D.par k) - Y‖ ^ 2 + 2 * D.h k * ⟪G (z (D.par k)), Y - z (D.par k)⟫
          + D.h k ^ 2 * ‖G (z (D.par k))‖ ^ 2 := by
        rw [hst, show z (D.par k) - D.h k • G (z (D.par k)) - Y
          = (z (D.par k) - Y) - D.h k • G (z (D.par k)) by abel, norm_sub_sq_real,
          inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm,
          ← neg_sub Y (z (D.par k)), inner_neg_right, norm_neg]
        ring
      rw [ite_eq_right (by omega : ¬ k = 0)]
      simp only [hPc, hpre, energy_path f (∇ f) D S x hD ω k k1 k2,
        ← hF, ← hG, ← hz, ← hs, cmp, hn, hgp]
      ring)
  have z0 : ∀ g : ℕ → ℝ, ∀ k ∈ Ico 1 D.n, (if k = 0 then 0 else g k) = g k := fun g k hk => by
    rw [ite_eq_right]; have := (mem_Ico.1 hk).1; omega
  have hsz := hb.size
  have split : ∀ a g : ℕ → ℝ, ∑ k ∈ range D.n, D.w k * (a k + if k = 0 then 0 else g k)
      = ∑ k ∈ range D.n, D.w k * a k + ∑ k ∈ Ico 1 D.n, D.w k * g k := by
    intro a g
    rw [r0 hD.n0, r0 hD.n0 fun k => D.w k * a k, ite_eq_left rfl, add_zero, add_assoc,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k hk => by rw [z0 g k hk]; ring
  rw [split] at t1 t2
  have k1 : (∑ i ∈ range D.n, D.q i * (pre i + (2 * D.H i * F (z i) - D.H i ^ 2 * ‖G (z i)‖ ^ 2)
          + t * (Pc i + 2 * D.H i * gp i + 2 * (D.y i - D.b i - D.H i) * F Y)))
        + ∑ i ∈ range D.n, D.r i * (pre i + (2 * D.L i * F (z i) - D.L i ^ 2 * ‖G (z i)‖ ^ 2)
          + t * (Pc i + 2 * D.L i * gp i - 2 * D.L i * F Y))
      = (∑ i ∈ range D.n, (D.q i + D.r i) * pre i)
        + (∑ i ∈ range D.n, (D.q i * (2 * D.H i * F (z i) - D.H i ^ 2 * ‖G (z i)‖ ^ 2)
          + D.r i * (2 * D.L i * F (z i) - D.L i ^ 2 * ‖G (z i)‖ ^ 2)))
        + t * ((∑ i ∈ range D.n, (D.q i + D.r i) * Pc i)
          + ∑ i ∈ range D.n, 2 * (D.q i * D.H i + D.r i * D.L i) * gp i)
        - 2 * t * F Y * ∑ i ∈ range D.n, (D.q i * (D.H i + D.b i - D.y i) + D.r i * D.L i) := by
    simp only [mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have k2 : ∑ k ∈ range D.n, D.w k * (cmp F (D.a k) (s k) (sE f (∇ f) (s k) (ω k)) (z k) Y
        - 2 * D.a k * F Y)
      = (∑ k ∈ range D.n, D.w k * cmp F (D.a k) (s k) (sE f (∇ f) (s k) (ω k)) (z k) Y)
        - 2 * F Y * ∑ k ∈ range D.n, D.w k * D.a k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  have k3 : ∑ k ∈ Ico 1 D.n, D.w k * (2 * D.h k * gp (D.par k) - 2 * D.h k * F Y)
      = (∑ k ∈ Ico 1 D.n, D.w k * (2 * D.h k * gp (D.par k)))
        - 2 * F Y * ∑ k ∈ Ico 1 D.n, D.w k * D.h k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [k2, k3] at t2
  simp only [sum_add_distrib (f := fun i => D.q i * (pre i + _ + _)),
    sum_add_distrib (f := fun i => D.r i * (pre i + _ + _))]
  simp only [full, br, gap, ← hz, ← hs]
  have e5 : ∀ (a b c d u v : ℝ), a + b = u → u + c + d = v → a + c + (b + d) = v :=
    fun a b c d u v h1 h2 => by linarith
  refine e5 _ _ _ _ _ _ k1 ?_
  rw [t1, t2]
  linear_combination (-2 * t * F Y) * hsz

end Words

end Rec
