import LeanCertificates.Joint
import LeanCertificates.GD

/-!
# Averages with values in a vector space, and the variance decomposition

`IsQuad Q` says that `Q` satisfies `𝔼 Q(R) = Q(𝔼 R) + 𝔼 Q(R - 𝔼 R)`. Revealing the independent
draws one node at a time turns a lower bound `Q ≥ κ_k ‖·‖²` on the increments of node `k` into a
payment of `κ_k` times the conditional variance at every node simultaneously.
-/

open scoped RealInnerProductSpace

namespace Rec

section Mod
variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']

/-- Average of a vector-valued function. -/
def exv (L : WLaw) (φ : Draw → W) : W := (L.map fun a => a.1 • φ a.2).sum

@[simp] theorem exv_nil (φ : Draw → W) : exv [] φ = 0 := rfl
@[simp] theorem exv_cons (a L) (φ : Draw → W) : exv (a :: L) φ = a.1 • φ a.2 + exv L φ := by
  simp [exv]

theorem exv_real (L : WLaw) (φ : Draw → ℝ) : exv L φ = ex L φ := by simp [exv, ex]

theorem exv_map (T : W →ₗ[ℝ] W') (L : WLaw) (φ : Draw → W) :
    T (exv L φ) = exv L fun a => T (φ a) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem exv_add (L : WLaw) (φ ψ : Draw → W) :
    exv L (fun a => φ a + ψ a) = exv L φ + exv L ψ := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [exv_cons, ih, smul_add]; abel

theorem exv_smul (L : WLaw) (c : ℝ) (φ : Draw → W) :
    exv L (fun a => c • φ a) = c • exv L φ := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [exv_cons, ih, smul_add, smul_comm c]

theorem exv_const {L : WLaw} (h : ex L (fun _ => 1) = 1) (v : W) : exv L (fun _ => v) = v := by
  have : ∀ L : WLaw, exv L (fun _ => v) = ex L (fun _ => 1) • v := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp [ih, add_smul]
  rw [this, h, one_smul]

theorem exv_sub (L : WLaw) (φ ψ : Draw → W) :
    exv L (fun a => φ a - ψ a) = exv L φ - exv L ψ := by
  have := exv_add L φ (fun a => (-1 : ℝ) • ψ a)
  rw [exv_smul] at this
  simpa [sub_eq_add_neg] using this

theorem exv_congr {L : WLaw} {φ ψ : Draw → W} (h : ∀ a ∈ L, φ a.2 = ψ a.2) :
    exv L φ = exv L ψ := by
  unfold exv
  rw [List.map_congr_left fun a ha => by rw [h a ha]]

theorem exv_apply {ι : Type*} (L : WLaw) (φ : Draw → ι → W) (i : ι) :
    exv L φ i = exv L fun a => φ a i := exv_map (LinearMap.proj i) L φ

def avgv (C : ℕ → WLaw) (k : ℕ) (Φ : Draws → W) : Draws → W := fun ω =>
  exv (C k) fun d => Φ (Function.update ω k d)

def jointv (C : ℕ → WLaw) (ks : List ℕ) (Φ : Draws → W) : Draws → W := ks.foldr (avgv C) Φ

theorem jointv_cons (C : ℕ → WLaw) (k ks) (Φ : Draws → W) :
    jointv C (k :: ks) Φ = avgv C k (jointv C ks Φ) := rfl

theorem jointv_apply {ι : Type*} (C : ℕ → WLaw) (ks : List ℕ) (Φ : Draws → ι → W) (i : ι)
    (ω : Draws) : jointv C ks Φ ω i = jointv C ks (fun ω => Φ ω i) ω := by
  induction ks generalizing ω with
  | nil => rfl
  | cons k ks ih =>
    simp only [jointv_cons, avgv, exv_apply]
    exact exv_congr fun a _ => ih _

/-- Averages over nodes on which a function does not depend change nothing. -/
theorem jointv_drop {C : ℕ → WLaw} {ks : List ℕ} (h1 : ∀ k ∈ ks, ex (C k) (fun _ => 1) = 1)
    {Φ : Draws → W} (h : ∀ k ∈ ks, ∀ ω d, Φ (Function.update ω k d) = Φ ω) :
    jointv C ks Φ = Φ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [jointv_cons, ih (fun j hj => h1 j (by simp [hj])) fun j hj => h j (by simp [hj])]
    funext ω
    simp only [avgv, h k (by simp) ω, exv_const (h1 k (by simp))]

/-- Dependence is inherited by averages. -/
theorem jointv_indep {C : ℕ → WLaw} {ks : List ℕ} {Φ : Draws → W} {j : ℕ}
    (h : ∀ ω d, Φ (Function.update ω j d) = Φ ω) (ω : Draws) (d : Draw) :
    jointv C ks Φ (Function.update ω j d) = jointv C ks Φ ω := by
  induction ks generalizing ω with
  | nil => exact h ω d
  | cons k ks ih =>
    simp only [jointv_cons, avgv]
    refine exv_congr fun a _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_comm hjk]; exact ih _

/-- `𝔼 Q(R) = Q(𝔼 R) + 𝔼 Q(R - 𝔼 R)` for every probability law. -/
def IsQuad (Q : W → ℝ) : Prop := ∀ (L : WLaw), ex L (fun _ => 1) = 1 → ∀ R : Draw → W,
  ex L (fun a => Q (R a)) = Q (exv L R) + ex L fun a => Q (R a - exv L R)

theorem IsQuad.zero : IsQuad (fun _ : W => 0) := fun L _ _ => by rw [ex_const L 0]; simp

theorem IsQuad.add {Q Q' : W → ℝ} (h : IsQuad Q) (h' : IsQuad Q') :
    IsQuad fun v => Q v + Q' v := fun L hL R => by
  simp only [ex_add, h L hL R, h' L hL R]; ring

theorem IsQuad.mul {Q : W → ℝ} (h : IsQuad Q) (c : ℝ) : IsQuad fun v => c * Q v :=
  fun L hL R => by simp only [ex_mul, h L hL R]; ring

theorem IsQuad.comp {Q : W' → ℝ} (h : IsQuad Q) (T : W →ₗ[ℝ] W') : IsQuad fun v => Q (T v) :=
  fun L hL R => by
    have := h L hL fun a => T (R a)
    simp only [exv_map, map_sub] at this ⊢
    exact this

theorem IsQuad.sum {ι : Type*} {l : List ι} {Q : ι → W → ℝ} (h : ∀ i ∈ l, IsQuad (Q i)) :
    IsQuad fun v => (l.map fun i => Q i v).sum := by
  induction l with
  | nil => simpa using IsQuad.zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- **Variance decomposition.** Suppose the term `X k` of node `k`, together with `Q` of the
increment caused by node `k`, has nonnegative average. Then all node terms are paid at once. -/
theorem joint_quad {C : ℕ → WLaw} {Q : W → ℝ} (hQ : IsQuad Q) (R : Draws → W)
    (X : ℕ → Draws → ℝ) (ks : List ℕ) (hn : ks.Nodup) (h0 : ∀ k ∈ ks, ∀ a ∈ C k, 0 ≤ a.1)
    (h1 : ∀ k ∈ ks, ex (C k) (fun _ => 1) = 1)
    (hX : ∀ (k : ℕ) (js : List ℕ), (k :: js) <:+ ks → ∀ j ∈ js, ∀ ω d,
      X k (Function.update ω j d) = X k ω)
    (hB : ∀ (k : ℕ) (js : List ℕ), (k :: js) <:+ ks → ∀ ω,
      0 ≤ avg C k (fun ω' => X k ω' + Q (jointv C js R ω' - jointv C (k :: js) R ω)) ω)
    (ω : Draws) :
    Q (jointv C ks R ω) ≤ joint C ks (fun ω => Q (R ω) + (ks.map fun k => X k ω).sum) ω := by
  induction ks generalizing ω with
  | nil => simp [jointv, joint]
  | cons k js ih =>
    have hs : ∀ {l}, l <:+ js → l <:+ k :: js := fun h => h.trans (List.suffix_cons k js)
    have ih' := ih (List.nodup_cons.1 hn).2 (fun j hj => h0 j (by simp [hj]))
      (fun j hj => h1 j (by simp [hj])) (fun j l h => hX j l (hs h)) (fun j l h => hB j l (hs h))
    have hk1 := h1 k (by simp)
    -- the term of node `k` does not see the later nodes
    have e1 : joint C js (fun ω => Q (R ω) + ((k :: js).map fun k => X k ω).sum)
        = fun ω => X k ω + joint C js (fun ω => Q (R ω) + (js.map fun k => X k ω).sum) ω := by
      have hd : joint C js (X k) = X k := joint_drop (fun j hj => h1 j (by simp [hj]))
        fun j hj => hX k js (List.suffix_refl _) j hj
      rw [show (fun ω => Q (R ω) + ((k :: js).map fun k => X k ω).sum)
        = fun ω => X k ω + (Q (R ω) + (js.map fun k => X k ω).sum) by
          funext ω; simp only [List.map_cons, List.sum_cons]; ring, joint_add, hd]
    have e2 : joint C (k :: js) (fun ω => Q (R ω) + ((k :: js).map fun k => X k ω).sum) ω
        = avg C k (joint C js fun ω => Q (R ω) + ((k :: js).map fun k => X k ω).sum) ω := rfl
    rw [e2, e1]
    have h2 := hQ (C k) hk1 fun d => jointv C js R (Function.update ω k d)
    have h3 := hB k js (List.suffix_refl _) ω
    have e3 : exv (C k) (fun d => jointv C js R (Function.update ω k d))
        = jointv C (k :: js) R ω := rfl
    rw [e3] at h2
    simp only [avg, ex_add] at h3 ⊢
    have h4 : ex (C k) (fun d => Q (jointv C js R (Function.update ω k d)))
        ≤ ex (C k) fun d => joint C js (fun ω => Q (R ω) + (js.map fun k => X k ω).sum)
          (Function.update ω k d) := ex_mono (h0 k (by simp)) fun a _ => ih' _
    linarith

theorem joint_mono_all {C : ℕ → WLaw} {ks : List ℕ} (h0 : ∀ k ∈ ks, ∀ a ∈ C k, 0 ≤ a.1)
    {Φ Ψ : Draws → ℝ} (h : ∀ ω, Φ ω ≤ Ψ ω) (ω : Draws) : joint C ks Φ ω ≤ joint C ks Ψ ω := by
  induction ks generalizing ω with
  | nil => exact h ω
  | cons k ks ih =>
    simp only [joint, List.foldr_cons] at ih ⊢
    exact ex_mono (h0 k (by simp)) fun a _ =>
      ih (fun j hj => h0 j (by simp [hj])) (Function.update ω k a.2)

theorem joint_nonneg_all {C : ℕ → WLaw} {ks : List ℕ} (h0 : ∀ k ∈ ks, ∀ a ∈ C k, 0 ≤ a.1) {k : ℕ}
    (hk : k ∈ ks) (hn : ks.Nodup) {Φ : Draws → ℝ} (h : ∀ ω, 0 ≤ avg C k Φ ω) (ω : Draws) :
    0 ≤ joint C ks Φ ω := by
  have hp := List.perm_cons_erase hk
  have hn' : k ∉ ks.erase k := by rw [hn.mem_erase_iff]; simp
  rw [joint_perm hp hn, show joint C (k :: ks.erase k) Φ = avg C k (joint C (ks.erase k) Φ)
    from rfl, ← joint_avg hn']
  have := joint_mono_all (C := C) (ks := ks.erase k) (fun j hj => h0 j (List.mem_of_mem_erase hj))
    (Φ := fun _ => 0) (Ψ := avg C k Φ) h ω
  rwa [joint_zero] at this

/-- Average of a function of one draw. -/
theorem joint_coord {C : ℕ → WLaw} {ks : List ℕ} (hn : ks.Nodup) {k : ℕ} (hk : k ∈ ks)
    (h1 : ∀ j ∈ ks, j ≠ k → ex (C j) (fun _ => 1) = 1) (φ : Draw → ℝ) (ω : Draws) :
    joint C ks (fun ω => φ (ω k)) ω = ex (C k) φ := by
  have hp := List.perm_cons_erase hk
  rw [joint_perm hp hn]
  show avg C k (joint C (ks.erase k) fun ω => φ (ω k)) ω = _
  rw [joint_drop (fun j hj => h1 j (List.mem_of_mem_erase hj) (hn.mem_erase_iff.1 hj).1)
    fun j hj ω d => by rw [Function.update_of_ne (Ne.symm (hn.mem_erase_iff.1 hj).1)]]
  simp [avg]

end Mod

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ex_inner_right (L : WLaw) (v : V) (φ : Draw → V) :
    ex L (fun a => ⟪v, φ a⟫) = ⟪v, exv L φ⟫ := by
  have := exv_map (innerSL ℝ v).toLinearMap L φ
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at this
  rw [this, exv_real]

theorem ex_inner_left (L : WLaw) (v : V) (φ : Draw → V) :
    ex L (fun a => ⟪φ a, v⟫) = ⟪exv L φ, v⟫ := by
  rw [real_inner_comm, ← ex_inner_right]
  exact ex_congr fun a _ => real_inner_comm _ _

theorem ex_sub (L : WLaw) (φ ψ : Draw → ℝ) :
    ex L (fun a => φ a - ψ a) = ex L φ - ex L ψ := by
  simpa [exv_real] using exv_sub L φ ψ

theorem isQuad_inner {ι : Type*} (i j : ι) : IsQuad fun v : ι → V => ⟪v i, v j⟫ := by
  intro L hL R
  have h : ∀ a, ⟪(R a - exv L R) i, (R a - exv L R) j⟫
      = ⟪R a i, R a j⟫ - ⟪R a i, exv L R j⟫ - (⟪exv L R i, R a j⟫ - ⟪exv L R i, exv L R j⟫) := by
    intro a
    simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]; ring
  simp only [h, ex_sub]
  have h1 := ex_inner_left L (exv L R j) fun a => R a i
  have h2 := ex_inner_right L (exv L R i) fun a => R a j
  rw [← exv_apply] at h1 h2
  rw [h1, h2, ex_const, hL]; ring

/-- Mean squared distance to a fixed point. -/
theorem ex_dist (L : WLaw) (hL : ex L (fun _ => 1) = 1) (φ : Draw → V) (y : V) :
    ex L (fun a => ‖φ a - y‖ ^ 2) = ex L (fun a => ‖φ a - exv L φ‖ ^ 2) + ‖exv L φ - y‖ ^ 2 := by
  have h : ∀ a, ‖φ a - y‖ ^ 2 = ‖φ a - exv L φ‖ ^ 2 + (2 * ⟪φ a, exv L φ - y⟫
      + (‖exv L φ - y‖ ^ 2 - 2 * ⟪exv L φ, exv L φ - y⟫)) := by
    intro a
    have := norm_add_sq_real (φ a - exv L φ) (exv L φ - y)
    rw [sub_add_sub_cancel, inner_sub_left] at this
    linarith
  simp only [h, ex_add, ex_mul]
  rw [ex_inner_left, ex_const, hL]; ring

/-- Jensen for a function with supporting hyperplanes. -/
theorem ex_jensen {F : V → ℝ} {G : V → V} (hF : ∀ x y, F x + ⟪G x, y - x⟫ ≤ F y) (L : WLaw)
    (h0 : ∀ a ∈ L, 0 ≤ a.1) (hL : ex L (fun _ => 1) = 1) (φ : Draw → V) :
    F (exv L φ) ≤ ex L fun a => F (φ a) := by
  have h := ex_mono (L := L) (φ := fun a => F (exv L φ) + ⟪G (exv L φ), φ a - exv L φ⟫)
    (ψ := fun a => F (φ a)) h0 fun a _ => hF (exv L φ) (φ a.2)
  simp only [inner_sub_right, ex_add, ex_sub] at h
  rw [ex_inner_right, ex_const L (F _), ex_const L ⟪_, _⟫, hL] at h
  linarith

end Inner

end Rec
