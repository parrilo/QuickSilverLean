import LeanCertificates.GD

/-!
# Convex functions given by a value and a gradient map

`Cvx f g L`: `g` gives supporting hyperplanes of `f` everywhere and is `L`-Lipschitz. This is
equivalent to `f` being convex and differentiable with `L`-Lipschitz gradient `g`, and is much
easier to build by hand. `Attains v` says that some instance with unit starting distance has
final gap at least `v h` for every schedule `h`.
-/

open scoped RealInnerProductSpace Gradient
open GD Finset

namespace Lower

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Cvx (f : E → ℝ) (g : E → E) (L : ℝ) : Prop where
  sub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y
  lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖

namespace Cvx

theorem mono {f : E → ℝ} {g : E → E} {L L' : ℝ} (h : Cvx f g L) (hL : L ≤ L') : Cvx f g L' :=
  ⟨h.sub, fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

theorem zero : Cvx (fun _ : E => 0) (fun _ => 0) 0 := ⟨by simp, by simp⟩

theorem add {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E} {L₁ L₂ : ℝ} (h₁ : Cvx f₁ g₁ L₁) (h₂ : Cvx f₂ g₂ L₂) :
    Cvx (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) (L₁ + L₂) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [inner_add_left]; linarith [h₁.sub x y, h₂.sub x y]
  · have : g₁ x + g₂ x - (g₁ y + g₂ y) = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by abel
    rw [this]
    linarith [norm_add_le (g₁ x - g₁ y) (g₂ x - g₂ y), h₁.lip x y, h₂.lip x y]

theorem smul {f : E → ℝ} {g : E → E} {L c : ℝ} (h : Cvx f g L) (hc : 0 ≤ c) :
    Cvx (fun x => c * f x) (fun x => c • g x) (c * L) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [real_inner_smul_left, ← mul_add]; exact mul_le_mul_of_nonneg_left (h.sub x y) hc
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip x y) hc

/-- Precomposition with an affine map `x ↦ A x + b`, where `B` is the adjoint of `A`. -/
theorem comp {f : F → ℝ} {g : F → F} {L a : ℝ} (h : Cvx f g L) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E) (hAB : ∀ x y, ⟪B y, x⟫ = ⟪y, A x⟫)
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hB : ∀ y, ‖B y‖ ≤ a * ‖y‖) (b : F) :
    Cvx (fun x => f (A x + b)) (fun x => B (g (A x + b))) (a ^ 2 * L) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have := h.sub (A x + b) (A y + b)
    rw [hAB, map_sub]
    simpa using this
  · rw [← map_sub]
    have h1 := h.lip (A x + b) (A y + b)
    have e : A x + b - (A y + b) = A (x - y) := by rw [map_sub]; abel
    rw [e] at h1
    calc _ ≤ a * ‖g (A x + b) - g (A y + b)‖ := hB _
      _ ≤ a * (L * (a * ‖x - y‖)) := by gcongr; exact h1.trans (by gcongr; exact hA _)
      _ = _ := by ring

/-- Composition with a nondecreasing convex scalar function. -/
theorem outer {φ φ' : ℝ → ℝ} {l : ℝ} (h0 : ∀ s, 0 ≤ φ' s) (h1 : ∀ s, φ' s ≤ 1)
    (hs : ∀ s t, φ s + φ' s * (t - s) ≤ φ t) (hl : ∀ s t, |φ' s - φ' t| ≤ l * |s - t|)
    (hl0 : 0 ≤ l) {f : E → ℝ} {g : E → E} {L M : ℝ} (h : Cvx f g L) (hM : ∀ x, ‖g x‖ ≤ M) :
    Cvx (fun x => φ (f x)) (fun x => φ' (f x) • g x) (L + l * M ^ 2) := by
  have hf : ∀ x y, f x - f y ≤ M * ‖x - y‖ := fun x y => by
    have h2 := h.sub x y
    have h3 := real_inner_le_norm (g x) (x - y)
    have h4 : ⟪g x, y - x⟫ = -⟪g x, x - y⟫ := by rw [← inner_neg_right, neg_sub]
    have := mul_le_mul_of_nonneg_right (hM x) (norm_nonneg (x - y))
    linarith
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [real_inner_smul_left]
    have := mul_le_mul_of_nonneg_left (h.sub x y) (h0 (f x))
    linarith [hs (f x) (f y)]
  · have e : φ' (f x) • g x - φ' (f y) • g y
        = φ' (f x) • (g x - g y) + (φ' (f x) - φ' (f y)) • g y := by
      rw [smul_sub, sub_smul]; abel
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
    have h5 : |f x - f y| ≤ M * ‖x - y‖ := abs_sub_le_iff.2 ⟨hf x y, by
      rw [norm_sub_rev]; exact hf y x⟩
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (h0 _), Real.norm_eq_abs]
    have h6 : φ' (f x) * ‖g x - g y‖ ≤ 1 * (L * ‖x - y‖) :=
      mul_le_mul (h1 _) (h.lip x y) (norm_nonneg _) zero_le_one
    have h7 : |φ' (f x) - φ' (f y)| * ‖g y‖ ≤ l * (M * ‖x - y‖) * M :=
      mul_le_mul ((hl _ _).trans (by gcongr)) (hM y) (norm_nonneg _) (by positivity)
    linarith

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ}
    (h : ∀ i ∈ s, Cvx (f i) (g i) (L i)) :
    Cvx (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem hasGradient [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ} (h : Cvx f g L) (x : E) :
    HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun y => ‖y - x‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound L (Filter.Eventually.of_forall fun y => ?_)
    have h1 := h.sub x y
    have h2 := h.sub y x
    have h3 : ⟪g y, x - y⟫ = -⟪g y, y - x⟫ := by rw [← inner_neg_right, neg_sub]
    have h4 := real_inner_le_norm (g y - g x) (y - x)
    rw [inner_sub_left] at h4
    have h5 := mul_le_mul_of_nonneg_right (h.lip y x) (norm_nonneg (y - x))
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
    nlinarith
  · have : (fun y => ‖y - x‖ ^ 2) = fun y => ‖y - x‖ * ‖y - x‖ := by funext y; ring
    rw [this]
    have h0 : Filter.Tendsto (fun y => ‖y - x‖) (nhds x) (nhds 0) := by
      have : Continuous fun y => ‖y - x‖ := by fun_prop
      simpa using this.tendsto x
    have := (Asymptotics.isLittleO_one_iff ℝ).2 h0
    simpa using this.mul_isBigO (Asymptotics.isBigO_refl (fun y => ‖y - x‖) (nhds x)) |>.norm_right.of_norm_right

theorem smooth [CompleteSpace E] {f : E → ℝ} {g : E → E} (h : Cvx f g 1) {xs : E}
    (hm : ∀ x, f xs ≤ f x) : SmoothConvex f xs ∧ ∇ f = g := by
  have hg : ∇ f = g := funext fun x => (h.hasGradient x).gradient
  refine ⟨⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun x =>
    (h.hasGradient x).differentiableAt, ?_, hm⟩, hg⟩
  · set z := a • x + b • y
    have h1 := mul_le_mul_of_nonneg_left (h.sub z x) ha
    have h2 := mul_le_mul_of_nonneg_left (h.sub z y) hb
    have e : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have : a • (x - z) + b • (y - z) = 0 := by
        have : a • (x - z) + b • (y - z) = z - (a + b) • z := by
          simp only [z, smul_sub, add_smul]; abel
        rw [this, hab, one_smul, sub_self]
      rw [this, inner_zero_right]
    have h3 : f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith
  · rw [hg]
    exact LipschitzWith.of_dist_le_mul fun x y => by simpa [dist_eq_norm] using h.lip x y

end Cvx

/-- Transport of a run through a map that commutes with every step. -/
theorem run_map (T : E → F) (g : E → E) (k : F → F) (l : List ℝ)
    (h : ∀ x, ∀ t ∈ l, T (x - t • g x) = T x - t • k (T x)) (x : E) :
    T (run g x l) = run k (T x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih =>
    simp only [run]
    rw [ih (fun y s hs => h y s (by simp [hs])), h x t (by simp)]

end

/-! ### The clipped ramp -/

/-- `[s]_ρ`: zero for `s ≤ 0`, slope `s/ρ` up to `ρ`, slope one afterwards. -/
noncomputable def ramp (ρ s : ℝ) : ℝ := if s ≤ 0 then 0 else if s ≤ ρ then s ^ 2 / (2 * ρ) else s - ρ / 2
noncomputable def ramp' (ρ s : ℝ) : ℝ := max 0 (min 1 (s / ρ))

theorem ramp'_nonneg (ρ s) : 0 ≤ ramp' ρ s := le_max_left _ _
theorem ramp'_le (ρ s) : ramp' ρ s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp'_of_ge {ρ s : ℝ} (hρ : 0 < ρ) (h : ρ ≤ s) : ramp' ρ s = 1 := by
  have : 1 ≤ s / ρ := (one_le_div hρ).2 h
  simp [ramp', min_eq_left this]

theorem ramp'_of_nonpos {ρ s : ℝ} (hρ : 0 < ρ) (h : s ≤ 0) : ramp' ρ s = 0 := by
  have : s / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hρ.le
  exact max_eq_left ((min_le_right _ _).trans this)

theorem ramp'_mid {ρ s : ℝ} (hρ : 0 < ρ) (h : 0 ≤ s) (h1 : s ≤ ρ) : ramp' ρ s = s / ρ := by
  have h2 : s / ρ ≤ 1 := (div_le_one hρ).2 h1
  have h3 : 0 ≤ s / ρ := by positivity
  simp [ramp', min_eq_right h2, max_eq_right h3]

theorem ramp_of_nonpos {ρ s : ℝ} (h : s ≤ 0) : ramp ρ s = 0 := by simp [ramp, h]

theorem ramp_nonneg {ρ : ℝ} (hρ : 0 < ρ) (s) : 0 ≤ ramp ρ s := by
  unfold ramp
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · push Not at h1 h2; linarith

theorem ramp_ge {ρ : ℝ} (hρ : 0 < ρ) (s) : s - ρ / 2 ≤ ramp ρ s := by
  unfold ramp
  split_ifs with h1 h2
  · linarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (s - ρ)]
  · exact le_rfl

theorem ramp_le {ρ : ℝ} (hρ : 0 < ρ) (s) : ramp ρ s ≤ max s 0 := by
  unfold ramp
  split_ifs with h1 h2
  · exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_iff₀ (by positivity)]; push Not at h1; nlinarith
  · refine le_trans ?_ (le_max_left _ _); linarith

theorem ramp_sub {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) : ramp ρ s + ramp' ρ s * (t - s) ≤ ramp ρ t := by
  rcases le_or_gt s 0 with h | h
  · rw [ramp'_of_nonpos hρ h, ramp_of_nonpos h]; simpa using ramp_nonneg hρ t
  rcases le_or_gt s ρ with h1 | h1
  · have e : ramp ρ s = s ^ 2 / (2 * ρ) := by simp [ramp, not_le.2 h, h1]
    rw [e, ramp'_mid hρ h.le h1]
    have e2 : s ^ 2 / (2 * ρ) + s / ρ * (t - s) = (2 * s * t - s ^ 2) / (2 * ρ) := by
      field_simp; ring
    rw [e2, div_le_iff₀ (by positivity)]
    unfold ramp
    split_ifs with h2 h3
    · nlinarith
    · rw [div_mul_cancel₀ _ (by positivity)]; nlinarith [sq_nonneg (s - t)]
    · push Not at h3; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3.le), sq_nonneg (ρ - s)]
  · have e : ramp ρ s = s - ρ / 2 := by simp [ramp, not_le.2 h, not_le.2 h1]
    rw [e, ramp'_of_ge hρ h1.le]
    linarith [ramp_ge hρ t]

theorem ramp'_lip {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) : |ramp' ρ s - ramp' ρ t| ≤ 1 / ρ * |s - t| := by
  unfold ramp'
  have h1 := abs_max_sub_max_le_abs (min 1 (s / ρ)) (min 1 (t / ρ)) 0
  have h2 := abs_min_sub_min_le_max 1 (s / ρ) 1 (t / ρ)
  rw [max_comm 0, max_comm 0]
  refine h1.trans (h2.trans ?_)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hρ]
  exact le_of_eq (by ring)

/-! ### Attainable final gaps -/

/-- Some 1-smooth convex function with unit starting distance has final gap at least `v h` for
every nonnegative schedule `h` simultaneously. -/
def Attains (v : List ℝ → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (f : E → ℝ) (g : E → E) (x xs : E), Cvx f g 1 ∧ f xs = 0 ∧
    (∀ y, 0 ≤ f y) ∧ ‖x - xs‖ ≤ 1 ∧ ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → v h ≤ f (run g x h)

theorem Attains.mono {v w : List ℝ → ℝ} (h : Attains v)
    (hw : ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t) → w l ≤ v l) : Attains w := by
  obtain ⟨E, i1, i2, i3, f, g, x, xs, h1, h2, h3, h4, h5⟩ := h
  exact ⟨E, i1, i2, i3, f, g, x, xs, h1, h2, h3, h4, fun l hl => (hw l hl).trans (h5 l hl)⟩

/-- Independent blocks: weighted sums of attainable gaps are attainable. -/
theorem Attains.mix {ι : Type} [Fintype ι] (α : ι → ℝ) (hα : ∀ i, 0 < α i) (hs : ∑ i, α i ≤ 1)
    {v : ι → List ℝ → ℝ} (h : ∀ i, Attains (v i)) : Attains fun l => ∑ i, α i * v i l := by
  classical
  choose E i1 i2 i3 f g x xs h1 h2 h3 h4 h5 using h
  let s : ι → ℝ := fun i => √(α i)
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hα i)
  have hsq : ∀ i, s i * s i = α i := fun i => Real.mul_self_sqrt (hα i).le
  let f' : PiLp 2 E → ℝ := fun X => ∑ i, α i * f i ((s i)⁻¹ • X i)
  let g' : PiLp 2 E → PiLp 2 E := fun X => WithLp.toLp 2 fun i => s i • g i ((s i)⁻¹ • X i)
  refine ⟨PiLp 2 E, inferInstance, inferInstance, inferInstance, f', g',
    WithLp.toLp 2 fun i => s i • x i, WithLp.toLp 2 fun i => s i • xs i, ⟨fun X Y => ?_,
    fun X Y => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [f', g', PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left ((h1 i).sub ((s i)⁻¹ • X i) ((s i)⁻¹ • Y i)) (hα i).le
    refine le_trans (le_of_eq ?_) this
    rw [← smul_sub, real_inner_smul_right, mul_add, ← hsq i]
    simp only [PiLp.sub_apply, real_inner_smul_left]
    have := (hs0 i).ne'
    field_simp
  · rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [g', PiLp.sub_apply]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hs0 i).le]
    have := (h1 i).lip ((s i)⁻¹ • X i) ((s i)⁻¹ • Y i)
    rw [one_mul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 (hs0 i)).le] at this
    have h6 := mul_le_mul_of_nonneg_left this (hs0 i).le
    rwa [mul_inv_cancel_left₀ (hs0 i).ne'] at h6
  · simp only [f']
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inv_smul_smul₀ (hs0 i).ne', h2, mul_zero]
  · exact fun Y => Finset.sum_nonneg fun i _ => mul_nonneg (hα i).le (h3 i _)
  · have : ‖(WithLp.toLp 2 fun i => s i • x i : PiLp 2 E) - WithLp.toLp 2 fun i => s i • xs i‖ ^ 2
        ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hs
      simp only [PiLp.sub_apply]
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hsq]
      have := pow_le_one₀ (n := 2) (norm_nonneg _) (h4 i)
      nlinarith [hα i]
    nlinarith [norm_nonneg ((WithLp.toLp 2 fun i => s i • x i : PiLp 2 E)
      - WithLp.toLp 2 fun i => s i • xs i)]
  · intro l hl
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hα i).le
    refine (h5 i l hl).trans (le_of_eq ?_)
    have := run_map (fun X : PiLp 2 E => (s i)⁻¹ • X i) g' (g i) l (fun X t _ => by
      simp only [g', PiLp.sub_apply, PiLp.smul_apply]
      rw [smul_sub, smul_comm t, inv_smul_smul₀ (hs0 i).ne']) (WithLp.toLp 2 fun i => s i • x i)
    simp only at this
    rw [this, inv_smul_smul₀ (hs0 i).ne']

/-- The theorem's conclusion: one instance for all schedules of length `T`. -/
def HardInstance (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x xs : EuclideanSpace ℝ (Fin d)),
    SmoothConvex f xs ∧ ‖x - xs‖ ≤ 1 ∧ ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) →
      ε ≤ f (run (∇ f) x h) - f xs

theorem Attains.hard {v : List ℝ → ℝ} (h : Attains v) {T : ℕ} {ε : ℝ}
    (hv : ∀ h : List ℝ, h.length = T → (∀ t ∈ h, 0 ≤ t) → ε ≤ v h) : HardInstance T ε := by
  obtain ⟨E, i1, i2, i3, f, g, x, xs, h1, h2, h3, h4, h5⟩ := h
  let e := (stdOrthonormalBasis ℝ E).repr
  have H : Cvx (fun y => f (e.symm y)) (fun y => e (g (e.symm y))) 1 := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · have := h1.sub (e.symm a) (e.symm b)
      rwa [← map_sub, ← e.inner_map_map, e.apply_symm_apply] at this
    · have := h1.lip (e.symm a) (e.symm b)
      rwa [← map_sub, e.symm.norm_map, ← e.norm_map, map_sub] at this
  obtain ⟨H1, H2⟩ := H.smooth (xs := e xs) (fun y => by simp [h2, h3])
  refine ⟨_, _, e x, e xs, H1, by rw [← map_sub, e.norm_map]; exact h4, fun l hl h0 => ?_⟩
  rw [H2]
  have := run_map (fun y => e.symm y) (fun y => e (g (e.symm y))) g l
    (fun y t _ => by simp) (e x)
  rw [this]
  simpa [h2] using (hv l hl h0).trans (h5 l h0)

end Lower
