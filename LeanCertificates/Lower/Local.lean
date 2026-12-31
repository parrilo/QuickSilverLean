import LeanCertificates.Lower.Reduction

/-!
# The interface between the timer law and the convex realization

`pay κ ms r h` is the final objective of a single ramp chain in the ideal (exact-turn) model:
a ramp of slope `m` at distance `r` loses `m t` in a step `t`; if it is crossed, the overshoot
becomes the distance on the next slope of the list `ms`. The path counts only if at every step the
distance stays `≥ κ` or the overshoot is `≥ κ`, and the list of slopes is not exhausted.

`TimerLaw β` asks for finitely many weighted slope lists whose average payoff rises by `∑ h - ε`
on all schedules of `β`-cost at most one. `Realize` says that one chain is realized by a convex
function up to `ε`. Both together give `RampLemma β`.
-/

open scoped RealInnerProductSpace
open GD

namespace Lower

noncomputable def pay (κ : ℝ) : List ℝ → ℝ → List ℝ → ℝ
  | [], _, _ => 0
  | m :: _, r, [] => m * r
  | m :: ms, r, t :: h =>
    if m * t + κ ≤ r then pay κ (m :: ms) (r - m * t) h
    else if r + κ ≤ m * t then pay κ ms (m * t - r) h else 0

/-- Finite weighted lists of positive slopes: `c = (weight, first slope, later slopes)`. -/
def TimerLaw (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ (cs : List (ℝ × ℝ × List ℝ)) (κ : ℝ), 0 < κ ∧ κ ≤ 1 ∧
    (∀ c ∈ cs, 0 < c.1 ∧ 0 < c.2.1 ∧ ∀ m ∈ c.2.2, 0 < m) ∧
    ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → (h.map fun t => t ^ β).sum ≤ 1 →
      h.sum - ε ≤ (cs.map fun c => c.1 * (pay κ (c.2.1 :: c.2.2) 1 h - c.2.1)).sum

/-- `w` is a lower bound for the final value of a convex function, started at the origin with
value zero, on all schedules of total length at most one. -/
def Local (w : List ℝ → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (V : E → ℝ) (g : E → E) (L M : ℝ), 0 ≤ L ∧ Cvx V g L ∧
    (∀ x, ‖g x‖ ≤ M) ∧ V 0 = 0 ∧
    ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → w h ≤ V (run g 0 h)

def Realize : Prop := ∀ (κ : ℝ) (m : ℝ) (ms : List ℝ), 0 < κ → κ ≤ 1 → 0 < m → (∀ m ∈ ms, 0 < m) →
  ∀ ε > 0, Local fun h => pay κ (m :: ms) 1 h - m - ε

namespace Local

theorem mono {v w : List ℝ → ℝ} (h : Local v)
    (hw : ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t) → l.sum ≤ 1 → w l ≤ v l) : Local w := by
  obtain ⟨E, i1, i2, i3, V, g, L, M, h1, h2, h3, h4, h5⟩ := h
  exact ⟨E, i1, i2, i3, V, g, L, M, h1, h2, h3, h4, fun l a b => (hw l a b).trans (h5 l a b)⟩

theorem zero : Local fun _ => 0 :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ => 0, fun _ => 0, 0, 0, le_rfl, Cvx.zero,
    by simp, rfl, fun _ _ _ => le_rfl⟩

/-- Move the starting point to the origin and the starting value to zero. -/
theorem of_start {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E → E} {L M : ℝ} (hL : 0 ≤ L) (h : Cvx f g L) (hM : ∀ x, ‖g x‖ ≤ M) (x₀ : E)
    {w : List ℝ → ℝ}
    (hw : ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → w h ≤ f (run g x₀ h) - f x₀) : Local w := by
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun x => f (x + x₀) - f x₀,
    fun x => g (x + x₀), L, M, hL, ⟨fun x y => ?_, fun x y => ?_⟩, fun x => hM _, by simp,
    fun l h1 h2 => ?_⟩
  · have := h.sub (x + x₀) (y + x₀)
    rw [add_sub_add_right_eq_sub] at this; linarith
  · simpa using h.lip (x + x₀) (y + x₀)
  · have := run_map (fun x : E => x + x₀) (fun x => g (x + x₀)) g l (fun x t _ => by abel) 0
    simp only [zero_add] at this
    beta_reduce; rw [this]; exact hw l h1 h2

theorem smul {w : List ℝ → ℝ} (h : Local w) {a : ℝ} (ha : 0 < a) : Local fun l => a * w l := by
  obtain ⟨E, i1, i2, i3, V, g, L, M, h1, h2, h3, h4, h5⟩ := h
  set s := √a
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hsq : s * s = a := Real.mul_self_sqrt ha.le
  refine ⟨E, i1, i2, i3, fun x => a * V (s⁻¹ • x), fun x => s • g (s⁻¹ • x), L, s * M, h1,
    ⟨fun x y => ?_, fun x y => ?_⟩, fun x => ?_, by simp [h4], fun l a1 a2 => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h2.sub (s⁻¹ • x) (s⁻¹ • y)) ha.le
    refine le_trans (le_of_eq ?_) this
    rw [← smul_sub, real_inner_smul_right, real_inner_smul_left, mul_add, ← hsq]
    field_simp
  · have := h2.lip (s⁻¹ • x) (s⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le] at this
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    have := mul_le_mul_of_nonneg_left this hs.le
    refine this.trans (le_of_eq ?_)
    field_simp
  · rw [norm_smul, Real.norm_of_nonneg hs.le]; exact mul_le_mul_of_nonneg_left (h3 _) hs.le
  · have := run_map (fun x : E => s⁻¹ • x) (fun x => s • g (s⁻¹ • x)) g l (fun x t _ => by
      rw [smul_sub, smul_comm t, inv_smul_smul₀ hs.ne']) 0
    simp only [smul_zero] at this
    beta_reduce; rw [this]; exact mul_le_mul_of_nonneg_left (h5 l a1 a2) ha.le

theorem add {v w : List ℝ → ℝ} (h : Local v) (h' : Local w) : Local fun l => v l + w l := by
  obtain ⟨E, i1, i2, i3, V, g, L, M, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨F, j1, j2, j3, W, k, L', M', k1, k2, k3, k4, k5⟩ := h'
  have : FiniteDimensional ℝ (Pr E F) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (E × F)).symm
  refine ⟨Pr E F, inferInstance, inferInstance, inferInstance, fun p => V p.fst + W p.snd,
    fun p => pr (g p.fst) (k p.snd), L + L', M + M', by positivity,
    ⟨fun p q => ?_, fun p q => ?_⟩, fun p => ?_, by simp [h4, k4], fun l a b => ?_⟩
  · have := h2.sub p.fst q.fst
    have := k2.sub p.snd q.snd
    simp only [pr_inner, pr_fst, pr_snd, fst_sub', snd_sub']; linarith
  · have e : (pr (g p.fst) (k p.snd) - pr (g q.fst) (k q.snd) : Pr E F)
        = pr (g p.fst - g q.fst) (k p.snd - k q.snd) := by apply pr_ext <;> simp
    rw [e, add_mul]
    refine (norm_mk_le _ _).trans (add_le_add ((h2.lip _ _).trans ?_) ((k2.lip _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (norm_fst_le' (p - q)) h1
    · exact mul_le_mul_of_nonneg_left (norm_snd_le' (p - q)) k1
  · exact (norm_mk_le _ _).trans (add_le_add (h3 _) (k3 _))
  · have e1 := run_map (fun p : Pr E F => p.fst) (fun p => pr (g p.fst) (k p.snd)) g l
      (fun p t _ => by simp) 0
    have e2 := run_map (fun p : Pr E F => p.snd) (fun p => pr (g p.fst) (k p.snd)) k l
      (fun p t _ => by simp) 0
    simp only [fst_zero', snd_zero'] at e1 e2
    simp only [e1, e2]
    exact add_le_add (h5 l a b) (k5 l a b)

theorem sum {ι : Type*} (cs : List ι) (w : ι → List ℝ → ℝ) (h : ∀ c ∈ cs, Local (w c)) :
    Local fun l => (cs.map fun c => w c l).sum := by
  induction cs with
  | nil => simpa using zero
  | cons c cs ih =>
    simpa using (h c (by simp)).add (ih fun d hd => h d (by simp [hd]))

end Local

theorem ramp_of_local {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (h : ∀ ε > 0, ∃ w, Local w ∧
    ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t) → (l.map fun t => t ^ β).sum ≤ 1 → l.sum - ε ≤ w l) :
    RampLemma β := by
  intro ε hε
  obtain ⟨w, ⟨E, i1, i2, i3, V, g, L, M, h1, h2, h3, h4, h5⟩, hw⟩ := h ε hε
  let e := (stdOrthonormalBasis ℝ E).repr
  refine ⟨_, fun x => V (e.symm x), fun x => e (g (e.symm x)), L, M, h1,
    ⟨⟨fun x y => ?_, fun x y => ?_⟩, fun x => ?_, by simp [h4], fun l a b => ?_⟩⟩
  · have := h2.sub (e.symm x) (e.symm y)
    rwa [← map_sub, ← e.inner_map_map, e.apply_symm_apply] at this
  · have := h2.lip (e.symm x) (e.symm y)
    rwa [← map_sub, e.symm.norm_map, ← e.norm_map, map_sub] at this
  · rw [e.norm_map]; exact h3 _
  · have := run_map (fun x => e.symm x) (fun x => e (g (e.symm x))) g l (fun x t _ => by simp) 0
    simp only [map_zero] at this
    rw [this]
    exact (hw l a b).trans (h5 l a (sum_le_one hβ1 hβ0 a b))

theorem sum_sub_eps (cs : List (ℝ × ℝ × List ℝ)) (f : ℝ × ℝ × List ℝ → ℝ) (δ : ℝ) :
    (cs.map fun c => c.1 * (f c - c.2.1 - δ)).sum
      = (cs.map fun c => c.1 * (f c - c.2.1)).sum - (cs.map fun c => c.1).sum * δ := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Interface theorem.** A timer law and the realization of single chains give the ramp lemma. -/
theorem ramp_of_timer {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr : Realize) (ht : TimerLaw β) :
    RampLemma β := by
  refine ramp_of_local hβ0 hβ1 fun ε hε => ?_
  obtain ⟨cs, κ, hκ, hκ1, hcs, h⟩ := ht (ε / 2) (by positivity)
  set S := (cs.map fun c => c.1).sum with hS
  have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hcs c hc).1.le
  set δ := ε / (2 * (S + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨_, Local.sum cs (fun c l => c.1 * (pay κ (c.2.1 :: c.2.2) 1 l - c.2.1 - δ)) fun c hc =>
    (hr κ c.2.1 c.2.2 hκ hκ1 (hcs c hc).2.1 (hcs c hc).2.2 δ hδ0).smul (hcs c hc).1, ?_⟩
  intro l a b
  have e := sum_sub_eps cs (fun c => pay κ (c.2.1 :: c.2.2) 1 l) δ
  rw [← hS] at e
  have h1 := h l a b
  have h2 : S * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [e]; linarith

end Lower

#print axioms Lower.ramp_of_timer
