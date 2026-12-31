import LeanCertificates.Lower.Basic

/-!
# Chaining ramps across a gap (Appendix C3)

A consumer is a convex function of an input coordinate `x` and internal coordinates. It sleeps
while `x ≤ b`. If `x` jumps past `b + B/2` then its final value is at least `v`, whatever
additional nonnegative pushes `x` receives. A link turns a consumer at the next scale into a
consumer at this scale, so a chain is built from its last link backwards.
-/

open scoped RealInnerProductSpace
open GD

namespace Lower

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section prod
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Pr (E F : Type*) := WithLp 2 (E × F)
abbrev pr (x : E) (y : F) : Pr E F := WithLp.toLp 2 (x, y)

@[simp] theorem pr_fst (x : E) (y : F) : (pr x y : Pr E F).fst = x := rfl
@[simp] theorem pr_snd (x : E) (y : F) : (pr x y : Pr E F).snd = y := rfl
@[simp] theorem fst_sub' (p q : Pr E F) : (p - q).fst = p.fst - q.fst := rfl
@[simp] theorem snd_sub' (p q : Pr E F) : (p - q).snd = p.snd - q.snd := rfl
@[simp] theorem fst_add' (p q : Pr E F) : (p + q).fst = p.fst + q.fst := rfl
@[simp] theorem snd_add' (p q : Pr E F) : (p + q).snd = p.snd + q.snd := rfl
@[simp] theorem fst_smul' (c : ℝ) (p : Pr E F) : (c • p).fst = c • p.fst := rfl
@[simp] theorem snd_smul' (c : ℝ) (p : Pr E F) : (c • p).snd = c • p.snd := rfl
@[simp] theorem fst_zero' : (0 : Pr E F).fst = 0 := rfl
@[simp] theorem snd_zero' : (0 : Pr E F).snd = 0 := rfl
theorem pr_ext {p q : Pr E F} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  apply (WithLp.ofLp_injective 2); exact Prod.ext h1 h2
theorem pr_inner (p q : Pr E F) : ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ := rfl
theorem re_inner (a b : ℝ) : ⟪a, b⟫ = b * a := rfl

theorem norm_mk_le (x : E) (y : F) : ‖(pr x y : Pr E F)‖ ≤ ‖x‖ + ‖y‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (pr x y : Pr E F)
  simp only [pr_fst, pr_snd] at h
  nlinarith [norm_nonneg (pr x y : Pr E F), norm_nonneg x, norm_nonneg y,
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem norm_fst_le' (p : Pr E F) : ‖p.fst‖ ≤ ‖p‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.snd‖]) (norm_nonneg _)

theorem norm_snd_le' (p : Pr E F) : ‖p.snd‖ ≤ ‖p‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.fst‖]) (norm_nonneg _)

theorem Cvx.liftSnd {f : F → ℝ} {g : F → F} {L : ℝ} (h : Cvx f g L) (hL : 0 ≤ L) :
    Cvx (fun p : Pr E F => f p.snd) (fun p => pr 0 (g p.snd)) L := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · have := h.sub p.snd q.snd
    simpa [pr_inner] using this
  · have h1 := h.lip p.snd q.snd
    have e : (pr 0 (g p.snd) - pr 0 (g q.snd) : Pr E F) = pr 0 (g p.snd - g q.snd) := by
      apply pr_ext <;> simp
    rw [e]
    refine (norm_mk_le _ _).trans ?_
    rw [norm_zero, zero_add]
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_snd_le' (p - q)) hL)

end prod

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Gradient descent with extra pushes on the first coordinate. -/
def drive (g : Pr ℝ E → Pr ℝ E) : List (ℝ × ℝ) → Pr ℝ E → Pr ℝ E
  | [], p => p
  | hs :: l, p => drive g l (p - hs.1 • g p + pr hs.2 0)

theorem drive_append (g : Pr ℝ E → Pr ℝ E) (l m p) :
    drive g (l ++ m) p = drive g m (drive g l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [drive, ih]

def Pos (l : List (ℝ × ℝ)) : Prop := ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2

structure Con (f : Pr ℝ E → ℝ) (g : Pr ℝ E → Pr ℝ E) (L b B v : ℝ) (P : List ℝ → Prop) :
    Prop where
  cvx : Cvx f g L
  nonneg : ∀ p, 0 ≤ f p
  sleep : ∀ x ≤ b, f (pr x 0) = 0 ∧ g (pr x 0) = 0
  win : ∀ l, Pos l → P (l.map Prod.fst) → ∀ x, b + B / 2 ≤ x → v ≤ f (drive g l (pr x 0))

theorem Con.weaken {f : Pr ℝ E → ℝ} {g} {L L' b B v v' : ℝ} {P P' : List ℝ → Prop}
    (h : Con f g L b B v P) (hL : L ≤ L') (hv : v' ≤ v)
    (hP : ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t) → P' l → P l) :
    Con f g L' b B v' P' :=
  ⟨h.cvx.mono hL, h.nonneg, h.sleep, fun l h1 h2 x hx => hv.trans (h.win l h1
    (hP _ (by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact (h1 p hp).1) h2) x hx)⟩

/-! ### The last consumer -/

theorem sq_max_sub (s t : ℝ) : max s 0 ^ 2 / 2 + max s 0 * (t - s) ≤ max t 0 ^ 2 / 2 := by
  rcases le_total s 0 with h | h <;> rcases le_total t 0 with h' | h' <;>
    simp only [max_eq_left, max_eq_right, h, h'] <;> nlinarith [sq_nonneg (s - t)]

theorem con_last {r b B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    Con (E := ℝ) (fun p => r * (max (p.fst - b) 0 ^ 2 / 2)) (fun p => pr (r * max (p.fst - b) 0) 0)
      r b B (r * B ^ 2 / 16) (fun h => r * h.sum ≤ 1 / 16) := by
  refine ⟨⟨fun p q => ?_, fun p q => ?_⟩, fun p => by positivity, fun x hx => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (sq_max_sub (p.fst - b) (q.fst - b)) hr.le
    simp only [pr_inner, re_inner, pr_fst, pr_snd, fst_sub', mul_zero,
      add_zero]
    refine le_trans (le_of_eq ?_) this
    ring
  · have e : (pr (r * max (p.fst - b) 0) 0 - pr (r * max (q.fst - b) 0) 0 : Pr ℝ ℝ)
        = pr (r * (max (p.fst - b) 0 - max (q.fst - b) 0)) 0 := by apply pr_ext <;> simp; ring
    rw [e]
    refine (norm_mk_le _ _).trans ?_
    rw [norm_zero, add_zero, norm_mul, Real.norm_of_nonneg hr.le]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := norm_fst_le' (p - q)
    rw [show p.fst - b - (q.fst - b) = (p - q).fst by simp]
    exact this
  · have : max (x - b) 0 = 0 := max_eq_right (by linarith)
    simp only [pr_fst, this]
    constructor
    · simp
    · apply pr_ext <;> simp
  · -- the excess shrinks by at most the total time
    have key : ∀ l : List (ℝ × ℝ), Pos l → ∀ (p : Pr ℝ ℝ) (c : ℝ), 0 ≤ c → c ≤ p.fst - b →
        r * (l.map Prod.fst).sum ≤ 1 →
        c * (1 - r * (l.map Prod.fst).sum)
          ≤ (drive (fun p : Pr ℝ ℝ => pr (r * max (p.fst - b) 0) 0) l p).fst - b := by
      intro l
      induction l with
      | nil => intro _ p c _ h _; simpa [drive] using h
      | cons a l ih =>
        intro hp p c hc h hs
        have ha := hp a (by simp)
        have hl : Pos l := fun q hq => hp q (by simp [hq])
        have hl0 : 0 ≤ (l.map Prod.fst).sum := List.sum_nonneg fun t ht => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht; exact (hl q hq).1
        simp only [List.map_cons, List.sum_cons] at hs ⊢
        have h1 : r * a.1 ≤ 1 := by nlinarith [mul_nonneg hr.le hl0]
        have h2 : r * (l.map Prod.fst).sum ≤ 1 := by nlinarith [mul_nonneg hr.le ha.1]
        have hm : max (p.fst - b) 0 = p.fst - b := max_eq_left (hc.trans h)
        have := ih hl (p - a.1 • (pr (r * max (p.fst - b) 0) 0) + pr a.2 0) (c * (1 - r * a.1))
          (mul_nonneg hc (by linarith)) (by
            simp only [fst_add', fst_sub', fst_smul', hm, smul_eq_mul, pr_fst]
            nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 - r * a.1), ha.2]) h2
        simp only [drive]
        refine le_trans ?_ this
        nlinarith [mul_nonneg hc (mul_nonneg (mul_nonneg hr.le ha.1) (mul_nonneg hr.le hl0))]
    intro l hl hP x hx
    have h1 := key l hl (pr x 0) (B / 2) (by positivity) (by simp; linarith) (by linarith)
    have h2 : 15 / 32 * B ≤ (drive (fun p : Pr ℝ ℝ => pr (r * max (p.fst - b) 0) 0) l
        (pr x 0)).fst - b := by nlinarith
    have h3 := h2.trans (le_max_left _ 0)
    have h4 : (15 / 32 * B) ^ 2 ≤ max ((drive (fun p : Pr ℝ ℝ => pr (r * max (p.fst - b) 0) 0) l
        (pr x 0)).fst - b) 0 ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h4 hr.le, mul_pos hr (pow_pos hB 2)]

/-! ### A link -/

/-- What a ramp must do: remain within `ε` of the elapsed time, on every list of cost at most 1. -/
structure RampFn (β ε LV M : ℝ) (V : Y → ℝ) (gV : Y → Y) : Prop where
  cvx : Cvx V gV LV
  bdd : ∀ y, ‖gV y‖ ≤ M
  zero : V 0 = 0
  up : ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → (h.map fun t => t ^ β).sum ≤ 1 →
    h.sum - ε ≤ V (run gV 0 h)

theorem sum_le_one {β : ℝ} (h1 : β ≤ 1) (h0 : 0 < β) {h : List ℝ} (hn : ∀ t ∈ h, 0 ≤ t)
    (hs : (h.map fun t => t ^ β).sum ≤ 1) : h.sum ≤ 1 := by
  refine le_trans ?_ hs
  rw [show h.sum = (h.map id).sum by simp]
  refine List.sum_le_sum fun t ht => ?_
  have h2 : t ^ β ≤ 1 := (List.single_le_sum (by
    simpa using fun s hs => Real.rpow_nonneg (hn s hs) β) _ (List.mem_map_of_mem ht)).trans hs
  have h3 : t ≤ 1 := by
    by_contra h; push Not at h
    exact absurd h2 (not_le.2 (Real.one_lt_rpow h h0))
  exact Real.self_le_rpow_of_le_one (hn t ht) h3 h1

section link
variable (V : Y → ℝ) (gV : Y → Y) (W : Pr ℝ E → ℝ) (gW : Pr ℝ E → Pr ℝ E) (A B b c : ℝ)

/-- The affine-plus-ramp expression inside the bracket of a link. -/
noncomputable def lJ (p : Pr ℝ (Pr Y (Pr ℝ E))) : ℝ :=
  (p.fst - b) / (4 * B) + A ^ 2 * V ((A * B)⁻¹ • p.snd.fst) - A / B * p.snd.snd.fst
noncomputable def lJ' (p : Pr ℝ (Pr Y (Pr ℝ E))) : Pr ℝ (Pr Y (Pr ℝ E)) :=
  pr (1 / (4 * B)) (pr ((A / B) • gV ((A * B)⁻¹ • p.snd.fst)) (pr (-(A / B)) 0))
noncomputable def lF (p : Pr ℝ (Pr Y (Pr ℝ E))) : ℝ :=
  c * ramp (1 / 32) (lJ V A B b p) + W p.snd.snd
noncomputable def lG (p : Pr ℝ (Pr Y (Pr ℝ E))) : Pr ℝ (Pr Y (Pr ℝ E)) :=
  c • (ramp' (1 / 32) (lJ V A B b p) • lJ' gV A B p) + pr 0 (pr 0 (gW p.snd.snd))

variable {V gV W gW A B b c}

theorem lJ_cvx {LV M : ℝ} (hV : Cvx V gV LV) (hM : ∀ y, ‖gV y‖ ≤ M) (hA : 0 < A) (hB : 0 < B)
    (hL : 0 ≤ LV) : Cvx (lJ (E := E) V A B b) (lJ' gV A B) (LV / B ^ 2) ∧
    ∀ p, ‖lJ' (E := E) gV A B p‖ ≤ (1 / 4 + A * M + A) / B := by
  have hAB : 0 < A * B := mul_pos hA hB
  refine ⟨⟨fun p q => ?_, fun p q => ?_⟩, fun p => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (hV.sub ((A * B)⁻¹ • p.snd.fst) ((A * B)⁻¹ • q.snd.fst)) (sq_nonneg A)
    rw [← smul_sub, real_inner_smul_right] at h1
    simp only [lJ, lJ', pr_inner, re_inner, pr_fst, pr_snd, fst_sub',
      snd_sub', inner_zero_left, add_zero, real_inner_smul_left]
    have e : A ^ 2 * ((A * B)⁻¹ * ⟪gV ((A * B)⁻¹ • p.snd.fst), q.snd.fst - p.snd.fst⟫)
        = A / B * ⟪gV ((A * B)⁻¹ • p.snd.fst), q.snd.fst - p.snd.fst⟫ := by field_simp
    rw [mul_add, e] at h1
    have e2 : (q.fst - p.fst) * (1 / (4 * B)) = (q.fst - b) / (4 * B) - (p.fst - b) / (4 * B) := by
      ring
    rw [e2]
    linarith
  · have e : lJ' (E := E) gV A B p - lJ' gV A B q
        = pr 0 (pr ((A / B) • (gV ((A * B)⁻¹ • p.snd.fst) - gV ((A * B)⁻¹ • q.snd.fst))) 0) := by
      rw [smul_sub]; exact pr_ext (by simp [lJ']) (pr_ext (by simp [lJ']) (by simp [lJ']))
    rw [e]
    refine (norm_mk_le _ _).trans ?_
    rw [norm_zero, zero_add]
    refine (norm_mk_le _ _).trans ?_
    rw [norm_zero, add_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := hV.lip ((A * B)⁻¹ • p.snd.fst) ((A * B)⁻¹ • q.snd.fst)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : ‖p.snd.fst - q.snd.fst‖ ≤ ‖p - q‖ :=
      (norm_fst_le' (p - q).snd).trans (norm_snd_le' (p - q))
    calc _ ≤ A / B * (LV * ((A * B)⁻¹ * ‖p - q‖)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by field_simp
  · refine (norm_mk_le _ _).trans ?_
    have h1 := norm_mk_le ((A / B) • gV ((A * B)⁻¹ • p.snd.fst)) (pr (-(A / B)) (0 : E))
    have h2 := norm_mk_le (-(A / B)) (0 : E)
    rw [norm_zero, add_zero, norm_neg, Real.norm_of_nonneg (by positivity)] at h2
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have h3 := mul_le_mul_of_nonneg_left (hM ((A * B)⁻¹ • p.snd.fst)) (by positivity : 0 ≤ A / B)
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * B))]
    have e : (1 / 4 + A * M + A) / B = 1 / (4 * B) + A / B * M + A / B := by field_simp
    rw [e]; linarith

/-- State while the link is active: the ramp coordinate runs GD on `V` with steps `u`, the output
coordinate counts time, and the input has been pulled back only a little. -/
structure St (gV : Y → Y) (A B b : ℝ) (u : List ℝ) (p : Pr ℝ (Pr Y (Pr ℝ E))) : Prop where
  x : b + B / 2 - B / 4 * u.sum ≤ p.fst
  y : p.snd.fst = (A * B) • run gV 0 u
  q : p.snd.snd = pr (A * B * u.sum) 0

theorem St.step {β ε LV M b' κ : ℝ} {u : List ℝ} {p : Pr ℝ (Pr Y (Pr ℝ E))}
    (h : St gV A B b u p) (hV : RampFn β ε LV M V gV) (hA : 0 < A) (hB : 0 < B)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε : A ^ 2 * ε ≤ 1 / 32) (hu : ∀ t ∈ u, 0 ≤ t)
    (hs : (u.map fun t => t ^ β).sum ≤ 1) (hsleep : ∀ x ≤ b', gW (pr x 0) = 0)
    (hz : A * B * u.sum ≤ b') {t s : ℝ} (hs0 : 0 ≤ s) (hκ : 0 < κ) :
    St gV A B b (u ++ [t / κ])
      (p - t • lG V gV gW A B b (B ^ 2 / κ) p + pr s 0) := by
  have hsum := sum_le_one hβ1 hβ0 hu hs
  have hAB : A * B ≠ 0 := (mul_pos hA hB).ne'
  have hact : ramp' (1 / 32) (lJ V A B b p) = 1 := by
    refine ramp'_of_ge (by norm_num) ?_
    have h1 := hV.up u hu hs
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg A)
    simp only [lJ, h.y, h.q, pr_fst, inv_smul_smul₀ hAB]
    have e : A / B * (A * B * u.sum) = A ^ 2 * u.sum := by field_simp
    have h3 : 1 / 16 ≤ (p.fst - b) / (4 * B) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h.x, mul_le_mul_of_nonneg_left hsum hB.le]
    rw [e]; linarith
  have hq0 : gW p.snd.snd = 0 := by rw [h.q]; exact hsleep _ hz
  have hsm : (u ++ [t / κ]).sum = u.sum + t / κ := by simp
  constructor
  · have := h.x
    simp only [lG, hact, hq0, lJ', pr_fst, pr_snd, hsm, fst_add', fst_sub', fst_smul',
      smul_eq_mul]
    have e : t * (B ^ 2 / κ * (1 * (1 / (4 * B))) + 0) = B / 4 * (t / κ) := by field_simp; ring
    rw [e]; linarith
  · simp only [lG, hact, hq0, lJ', pr_fst, pr_snd, fst_add', fst_sub', fst_smul',
      snd_add', snd_sub', snd_smul', h.y, inv_smul_smul₀ hAB, run_append, run,
      fst_zero', add_zero, one_smul]
    rw [smul_sub, smul_smul, smul_smul, smul_smul]
    congr 2
    field_simp
  · simp only [lG, hact, hq0, lJ', pr_fst, pr_snd, snd_add', snd_sub', snd_smul', h.q, hsm]
    have e : A * B * (u.sum + t / κ) = A * B * u.sum + t * (B ^ 2 / κ * (A / B)) := by
      field_simp
    have hq1 : gW (pr (A * B * u.sum) 0) = 0 := hsleep _ hz
    rw [e, hq1]
    apply pr_ext <;> simp

theorem St.gap {β ε LV M b' κ : ℝ} (hV : RampFn β ε LV M V gV) (hA : 0 < A) (hB : 0 < B)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε : A ^ 2 * ε ≤ 1 / 32) (hsleep : ∀ x ≤ b', gW (pr x 0) = 0)
    (hκ : 0 < κ) (l : List (ℝ × ℝ)) (hl : Pos l) (u : List ℝ) (p : Pr ℝ (Pr Y (Pr ℝ E)))
    (h : St gV A B b u p) (hu : ∀ t ∈ u, 0 ≤ t)
    (hs : ((u ++ l.map fun a => a.1 / κ).map fun t => t ^ β).sum ≤ 1)
    (hz : A * B * (u ++ l.map fun a => a.1 / κ).sum ≤ b') :
    St gV A B b (u ++ l.map fun a => a.1 / κ) (drive (lG V gV gW A B b (B ^ 2 / κ)) l p) := by
  induction l generalizing u p with
  | nil => simpa [drive] using h
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : Pos l := fun q hq => hl q (by simp [hq])
    have hr0 : ∀ t ∈ (a :: l).map fun a => a.1 / κ, 0 ≤ t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      exact div_nonneg (hl q hq).1 hκ.le
    have e : u ++ (a :: l).map (fun a => a.1 / κ) = (u ++ [a.1 / κ]) ++ l.map fun a => a.1 / κ := by
      simp
    have h1 : (u.map fun t => t ^ β).sum ≤ 1 := by
      rw [List.map_append, List.sum_append] at hs
      have : 0 ≤ (((a :: l).map fun a => a.1 / κ).map fun t => t ^ β).sum :=
        List.sum_nonneg fun y hy => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy; exact Real.rpow_nonneg (hr0 t ht) β
      linarith
    have h2 : A * B * u.sum ≤ b' := by
      rw [List.sum_append] at hz
      nlinarith [mul_nonneg (mul_pos hA hB).le (List.sum_nonneg hr0)]
    rw [e] at hs hz ⊢
    refine ih hl' _ _ (h.step hV hA hB hβ0 hβ1 hε hu h1 hsleep h2 ha.2 hκ) ?_ hs hz
    intro t ht
    rcases List.mem_append.1 ht with h3 | h3
    · exact hu t h3
    · rw [List.mem_singleton.1 h3]; exact div_nonneg ha.1 hκ.le

/-- The part behind the link is a consumer driven by nonnegative pushes. -/
theorem drive_proj (hA : 0 < A) (hB : 0 < B) (hc : 0 ≤ c) (l : List (ℝ × ℝ)) (hl : Pos l)
    (p : Pr ℝ (Pr Y (Pr ℝ E))) : ∃ l', Pos l' ∧ l'.map Prod.fst = l.map Prod.fst ∧
      (drive (lG V gV gW A B b c) l p).snd.snd = drive gW l' p.snd.snd := by
  induction l generalizing p with
  | nil => exact ⟨[], by simp [Pos], rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih (fun q hq => hl q (by simp [hq]))
      (p - a.1 • lG V gV gW A B b c p + pr a.2 0)
    have ha := hl a (by simp)
    refine ⟨(a.1, a.1 * (c * (ramp' (1 / 32) (lJ V A B b p) * (A / B)))) :: l', ?_, by simp [h2], ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · have := ramp'_nonneg (1 / 32) (lJ V A B b p)
        exact ⟨ha.1, mul_nonneg ha.1 (by positivity)⟩
      · exact h1 q hq
    · simp only [drive]
      rw [h3]
      congr 1
      simp only [lG, lJ']
      apply pr_ext
      · simp; ring
      · simp

/-- The schedules handled by a link: a cheap gap, a large step, and a rest for the next consumer. -/
def LinkP (β κ A B b' B' : ℝ) (P : List ℝ → Prop) (h : List ℝ) : Prop :=
  ∃ gap μ rest, h = gap ++ μ :: rest ∧ (gap.map fun t => (t / κ) ^ β).sum ≤ 1 ∧
    A * B * (gap.map fun t => t / κ).sum ≤ b' ∧
    b' + B' / 2 ≤ A * B * ((gap.map fun t => t / κ).sum + μ / κ) ∧ P rest

theorem Con.link {β ε LV M LW b' B' v κ : ℝ} {P : List ℝ → Prop} (hW : Con W gW LW b' B' v P)
    (hV : RampFn β ε LV M V gV) (hA : 0 < A) (hB : 0 < B) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε : A ^ 2 * ε ≤ 1 / 32) (hκ : 0 < κ) (hL : 0 ≤ LW) (hLV : 0 ≤ LV) (hb : 0 ≤ b') :
    Con (lF V W A B b (B ^ 2 / κ)) (lG V gV gW A B b (B ^ 2 / κ))
      ((LV + 32 * (1 / 4 + A * M + A) ^ 2) / κ + LW) b B v (LinkP β κ A B b' B' P) := by
  obtain ⟨hJ, hJM⟩ := lJ_cvx (E := E) (b := b) hV.cvx hV.bdd hA hB hLV
  have hc : 0 ≤ B ^ 2 / κ := by positivity
  refine ⟨?_, fun p => add_nonneg (mul_nonneg hc (ramp_nonneg (by norm_num) _)) (hW.nonneg _),
    fun x hx => ?_, ?_⟩
  · have h1 := (hJ.outer (φ := ramp (1 / 32)) (φ' := ramp' (1 / 32)) (l := 1 / (1 / 32))
      (ramp'_nonneg _) (ramp'_le _) (ramp_sub (by norm_num)) (ramp'_lip (by norm_num))
      (by norm_num) hJM).smul hc
    have h2 := ((hW.cvx.liftSnd (E := Y) hL).liftSnd (E := ℝ) hL)
    refine (h1.add h2).mono (le_of_eq ?_)
    field_simp
  · have hJ0 : lJ V A B b (pr x (0 : Pr Y (Pr ℝ E))) ≤ 0 := by
      have : (x - b) / (4 * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simpa [lJ, hV.zero] using this
    have h0 := hW.sleep 0 hb
    have e : (0 : Pr ℝ E) = pr 0 0 := pr_ext rfl rfl
    have h1 : W 0 = 0 := by rw [e]; exact h0.1
    have h2 : gW 0 = 0 := by rw [e]; exact h0.2
    constructor
    · simp only [lF, ramp_of_nonpos hJ0, pr_snd, snd_zero', h1]; simp
    · simp only [lG, ramp'_of_nonpos (by norm_num : (0 : ℝ) < 1 / 32) hJ0, pr_snd, snd_zero', h2]
      exact pr_ext (by simp) (pr_ext (by simp) (by simp))
  · rintro l hl ⟨gap, μ, rest, h1, h2, h3, h4, h5⟩ x hx
    obtain ⟨l₁, l₂', rfl, e1, h7⟩ := List.map_eq_append_iff.1 h1
    obtain ⟨a, l₂, rfl, e2, e3⟩ := List.map_eq_cons_iff.1 h7
    subst e1 e2 e3
    have hl1 : Pos l₁ := fun q hq => hl q (by simp [hq])
    have ha : 0 ≤ a.1 ∧ 0 ≤ a.2 := hl a (by simp)
    have hl2 : Pos l₂ := fun q hq => hl q (by simp [hq])
    have hsleep : ∀ x ≤ b', gW (pr x 0) = 0 := fun x hx => (hW.sleep x hx).2
    have s0 : St gV A B b [] (pr x (0 : Pr Y (Pr ℝ E))) :=
      ⟨by simpa using hx, by simp [run], by simp only [List.sum_nil, mul_zero]; rfl⟩
    have em : (l₁.map Prod.fst).map (fun t => t / κ) = l₁.map fun a => a.1 / κ := by
      simp [List.map_map, Function.comp_def]
    have em2 : ((l₁.map Prod.fst).map fun t => (t / κ) ^ β)
        = (l₁.map fun a => a.1 / κ).map fun t => t ^ β := by
      simp [List.map_map, Function.comp_def]
    rw [em] at h3 h4
    rw [em2] at h2
    have s1 := St.gap hV hA hB hβ0 hβ1 hε hsleep hκ l₁ hl1 _ _ s0 (by simp) (by rwa [List.nil_append])
      (by rwa [List.nil_append])
    rw [List.nil_append] at s1
    have hu : ∀ t ∈ l₁.map fun a => a.1 / κ, 0 ≤ t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      exact div_nonneg (hl1 q hq).1 hκ.le
    have s2 := s1.step hV hA hB hβ0 hβ1 hε hu h2 hsleep h3 (t := a.1) ha.2 hκ
    rw [drive_append]
    simp only [drive]
    obtain ⟨l', h8, h9, h10⟩ := drive_proj (V := V) (gV := gV) (gW := gW) (b := b) hA hB hc l₂ hl2 _
    simp only [lF]
    rw [h10, s2.q]
    refine (hW.win l' h8 (by rw [h9]; exact h5) _ ?_).trans
      (le_add_of_nonneg_left (mul_nonneg hc (ramp_nonneg (by norm_num) _)))
    simpa using h4

end link

/-! ### The opening ramp -/

theorem Con.open [FiniteDimensional ℝ E] {W : Pr ℝ E → ℝ} {gW : Pr ℝ E → Pr ℝ E}
    {L b B v r : ℝ} {P : List ℝ → Prop} (hW : Con W gW L b B v P) (hr : 0 < r) (hL0 : 0 ≤ L)
    (hL : 16 * r + L ≤ 1) (hb : 0 ≤ b) : ∃ w : List ℝ → ℝ, Attains w ∧ (∀ h, 0 ≤ w h) ∧
      ∀ pre μ rest, (∀ t ∈ pre ++ μ :: rest, 0 ≤ t) → r * pre.sum ≤ b →
        b + B / 2 ≤ r * (pre.sum + μ) → 2 * (r * pre.sum) ≤ 3 / 4 → P rest →
        v ≤ w (pre ++ μ :: rest) := by
  let J : Pr ℝ (Pr ℝ E) → ℝ := fun p => 1 - p.fst - p.snd.fst
  let J' : Pr ℝ (Pr ℝ E) → Pr ℝ (Pr ℝ E) := fun _ => pr (-1) (pr (-1) 0)
  have hJ : Cvx J J' 0 := by
    refine ⟨fun p q => ?_, fun p q => by simp [J']⟩
    simp only [J, J', pr_inner, re_inner, pr_fst, pr_snd, fst_sub', snd_sub', inner_zero_left]
    linarith
  have hJM : ∀ p, ‖J' p‖ ≤ 2 := fun p => by
    refine (norm_mk_le _ _).trans ?_
    have := norm_mk_le (-1 : ℝ) (0 : E)
    simp only [norm_neg, norm_one, norm_zero, add_zero] at this ⊢
    linarith
  let F : Pr ℝ (Pr ℝ E) → ℝ := fun p => r * ramp (1 / 4) (J p) + W p.snd
  let G : Pr ℝ (Pr ℝ E) → Pr ℝ (Pr ℝ E) := fun p => r • (ramp' (1 / 4) (J p) • J' p) + pr 0 (gW p.snd)
  have hF : Cvx F G 1 := by
    have h1 := (hJ.outer (φ := ramp (1 / 4)) (φ' := ramp' (1 / 4)) (l := 1 / (1 / 4))
      (ramp'_nonneg _) (ramp'_le _) (ramp_sub (by norm_num)) (ramp'_lip (by norm_num))
      (by norm_num) hJM).smul hr.le
    refine (h1.add (hW.cvx.liftSnd (E := ℝ) hL0)).mono (le_trans (le_of_eq ?_) hL)
    ring
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    add_nonneg (mul_nonneg hr.le (ramp_nonneg (by norm_num) _)) (hW.nonneg _)
  have e0 : (0 : Pr ℝ E) = pr 0 0 := pr_ext rfl rfl
  refine ⟨fun h => F (run G 0 h), ⟨Pr ℝ (Pr ℝ E), inferInstance, inferInstance, inferInstance, F, G,
    0, pr 1 0, hF, ?_, hF0, ?_, fun _ _ => le_rfl⟩, fun h => hF0 _, ?_⟩
  · have : J (pr 1 0) = 0 := by simp [J]
    simp only [F, this, ramp_of_nonpos le_rfl, pr_snd]
    rw [e0, (hW.sleep 0 hb).1]; simp
  · rw [zero_sub, norm_neg]
    refine (norm_mk_le _ _).trans (by simp)
  · intro pre μ rest h0 h1 h2 h3 h4
    -- until the opening mark both coordinates count time
    have key : ∀ l u : List ℝ, (∀ t ∈ l, 0 ≤ t) → 0 ≤ u.sum → r * (u ++ l).sum ≤ b →
        2 * (r * (u ++ l).sum) ≤ 3 / 4 → ∀ p : Pr ℝ (Pr ℝ E),
        p = pr (r * u.sum) (pr (r * u.sum) 0) →
        ∀ t, run G p (l ++ [t]) = pr (r * ((u ++ l).sum + t)) (pr (r * ((u ++ l).sum + t)) 0) := by
      intro l
      have step : ∀ s : ℝ, r * s ≤ b → 2 * (r * s) ≤ 3 / 4 → ∀ t : ℝ,
          (pr (r * s) (pr (r * s) 0) : Pr ℝ (Pr ℝ E)) - t • G (pr (r * s) (pr (r * s) 0))
            = pr (r * (s + t)) (pr (r * (s + t)) 0) := by
        intro s hs1 hs2 t
        have hact : ramp' (1 / 4) (J (pr (r * s) (pr (r * s) 0))) = 1 :=
          ramp'_of_ge (by norm_num) (by simp only [J, pr_fst, pr_snd]; linarith)
        simp only [G, hact, J', pr_snd, (hW.sleep _ hs1).2]
        refine pr_ext ?_ (pr_ext ?_ ?_) <;> simp <;> ring
      induction l with
      | nil =>
        intro u _ _ h1 h2 p hp t
        rw [List.append_nil] at h1 h2 ⊢
        rw [hp, List.nil_append]; simp only [run]; exact step _ h1 h2 t
      | cons a l ih =>
        intro u hl hu h1 h2 p hp t
        have hl' : 0 ≤ (a :: l).sum := List.sum_nonneg hl
        have hle : r * u.sum ≤ r * (u ++ a :: l).sum := by
          rw [List.sum_append]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le
        have e : u ++ a :: l = (u ++ [a]) ++ l := by simp
        simp only [List.cons_append, run]
        rw [hp, step _ (hle.trans h1) (by linarith)]
        rw [e] at h1 h2 ⊢
        exact ih (u ++ [a]) (fun t ht => hl t (by simp [ht]))
          (by simpa using add_nonneg hu (hl a (by simp))) h1 h2 _ (by simp) t
    have hr1 := key pre [] (fun t ht => h0 t (by simp [ht])) (by simp) (by simpa using h1)
      (by simpa using h3) 0 (pr_ext (by simp) (pr_ext (by simp) (by simp))) μ
    have proj : ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t) → ∀ p, ∃ l', Pos l' ∧ l'.map Prod.fst = l ∧
        (run G p l).snd = drive gW l' p.snd := by
      intro l
      induction l with
      | nil => exact fun _ p => ⟨[], by simp [Pos], rfl, rfl⟩
      | cons a l ih =>
        intro hl p
        obtain ⟨l', q1, q2, q3⟩ := ih (fun t ht => hl t (by simp [ht])) (p - a • G p)
        refine ⟨(a, a * (r * ramp' (1 / 4) (J p))) :: l', ?_, by simp [q2], ?_⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨hl a (by simp), mul_nonneg (hl a (by simp))
              (mul_nonneg hr.le (ramp'_nonneg _ _))⟩
          · exact q1 q hq
        · simp only [run, drive]
          rw [q3]
          congr 1
          simp only [G, J']
          apply pr_ext
          · simp; ring
          · simp
    obtain ⟨l', q1, q2, q3⟩ := proj rest (fun t ht => h0 t (by simp [ht])) (run G 0 (pre ++ [μ]))
    have e : pre ++ μ :: rest = (pre ++ [μ]) ++ rest := by simp
    show v ≤ F (run G 0 (pre ++ μ :: rest))
    rw [e, run_append]
    simp only [F]
    rw [q3, hr1]
    refine (hW.win l' q1 (by rw [q2]; exact h4) _ ?_).trans
      (le_add_of_nonneg_left (mul_nonneg hr.le (ramp_nonneg (by norm_num) _)))
    simpa using h2

/-! ### The whole chain for one list of choices -/

/-- `h` follows the choices `cs = [(l₁,j₁),…]` at scale `H`: each gap has `β`-cost at most `l` and
duration between `(j-1)H/2` and `jH/2`, and ends with a step of size at least `H`. -/
def Match (β H : ℝ) : List (ℕ × ℕ) → List ℝ → Prop
  | [], _ => True
  | c :: cs, h => ∃ gap μ rest, h = gap ++ μ :: rest ∧ H ≤ μ ∧
      (gap.map fun t => (t / H) ^ β).sum ≤ (c.1 : ℝ) ∧ 2 * (gap.sum / H) ≤ c.2 ∧
      (c.2 : ℝ) - 1 ≤ 2 * (gap.sum / H) ∧ Match β H cs rest

theorem sum_div {ι : Type*} (l : List ι) (φ : ι → ℝ) (c : ℝ) :
    (l.map fun t => φ t / c).sum = (l.map φ).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Amplification along the chain. -/
noncomputable def gain (A : ℝ) (cs : List (ℕ × ℕ)) : ℝ := (cs.map fun c => A / (c.1 : ℝ) ^ 2).prod

theorem chain {β ε LV M A H r : ℝ} {V : Y → ℝ} {gV : Y → Y} [FiniteDimensional ℝ Y]
    (hV : RampFn β ε LV M V gV)
    (hA : 0 < A) (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hε : A ^ 2 * ε ≤ 1 / 32) (hLV : 0 ≤ LV)
    (hH : 0 < H) (hr : 0 < r) (cs : List (ℕ × ℕ)) (hcs : ∀ c ∈ cs, 1 ≤ c.1) (b B : ℝ) (hB : 0 < B) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (W : Pr ℝ E → ℝ) (gW : Pr ℝ E → Pr ℝ E),
      Con W gW (r + cs.length * ((LV + 32 * (1 / 4 + A * M + A) ^ 2) / H)) b B
        (r * (B * gain A cs) ^ 2 / 16) (fun h => Match β H cs h ∧ r * h.sum ≤ 1 / 16) := by
  induction cs generalizing b B with
  | nil =>
    exact ⟨ℝ, inferInstance, inferInstance, inferInstance, _, _, (con_last hr hB).weaken (by simp)
      (by simp [gain]) (fun _ _ h => h.2)⟩
  | cons c cs ih =>
    have hc : (1 : ℝ) ≤ c.1 := by exact_mod_cast hcs c (by simp)
    set K : ℝ := (c.1 : ℝ) ^ 2 with hK
    have hK1 : 1 ≤ K := one_le_pow₀ hc
    have hK0 : 0 < K := by linarith
    have hB' : 0 < A * B / K := by positivity
    obtain ⟨E, i1, i2, i3, W, gW, h⟩ := ih (fun d hd => hcs d (by simp [hd]))
      (c.2 * (A * B / K) / 2) (A * B / K) hB'
    set Q := LV + 32 * (1 / 4 + A * M + A) ^ 2 with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hl := h.link (b := b) hV hA hB (by linarith) hβ1 hε (mul_pos hH hK0) (by positivity) hLV
      (by positivity)
    refine ⟨Pr Y (Pr ℝ E), inferInstance, inferInstance, inferInstance, _, _,
      hl.weaken ?_ (le_of_eq ?_) ?_⟩
    · have : Q / (H * K) ≤ Q / H := by
        gcongr; exact le_mul_of_one_le_right hH.le hK1
      simp only [List.length_cons]; push_cast; linarith
    · simp only [gain, List.map_cons, List.prod_cons]; rw [← hK]; field_simp
    · rintro l hl0 ⟨⟨gap, μ, rest, rfl, h1, h2, h3, h4, h5⟩, h6⟩
      have hg : ∀ t ∈ gap, 0 ≤ t := fun t ht => hl0 t (by simp [ht])
      have e : (gap.map fun t => t / (H * K)).sum = gap.sum / H / K := by
        rw [sum_div gap (fun t => t), List.map_id', div_div]
      refine ⟨gap, μ, rest, rfl, ?_, ?_, ?_, h5, ?_⟩
      · have hKβ : (c.1 : ℝ) ≤ K ^ β := by
          rw [hK, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          exact Real.self_le_rpow_of_one_le hc (by push_cast; linarith)
        have e2 : (gap.map fun t => (t / (H * K)) ^ β).sum
            = (gap.map fun t => (t / H) ^ β).sum / K ^ β := by
          rw [← sum_div]
          refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
          rw [← div_div, Real.div_rpow (div_nonneg (hg t ht) hH.le) hK0.le]
        rw [e2, div_le_one (by positivity)]
        exact h2.trans hKβ
      · rw [e]
        have := mul_le_mul_of_nonneg_left h3 hB'.le
        have e3 : A * B * (gap.sum / H / K) = A * B / K * (2 * (gap.sum / H)) / 2 := by ring
        rw [e3]; linarith
      · rw [e]
        have h7 : 1 ≤ μ / H := (one_le_div hH).2 h1
        have e3 : A * B * (gap.sum / H / K + μ / (H * K))
            = A * B / K * (2 * (gap.sum / H) + 2 * (μ / H)) / 2 := by field_simp
        rw [e3]
        have := mul_le_mul_of_nonneg_left (by linarith : (c.2 : ℝ) + 1 ≤
          2 * (gap.sum / H) + 2 * (μ / H)) hB'.le
        linarith
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.le) h6
        rw [List.sum_append, List.sum_cons]
        have := List.sum_nonneg hg
        have := hl0 μ (by simp)
        linarith

end Lower
