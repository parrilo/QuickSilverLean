import LeanCertificates.Lower.Clock
import LeanCertificates.Lower.Wall
import LeanCertificates.Lower.Turn

/-!
# Realizing a ramp chain by one convex function (Appendices C1, C2)

`Safe` is a game: gradient descent on `G` runs through the schedule while an adversary pushes the
first coordinate upwards, but only while it is below `-η`, and the total length of steps spent
there is at most `τ`. The final value is at least `c`. The pushes are those of the previous wall.
`HasTimer κ ms` builds such functions by induction on the list of slopes.
-/

open scoped RealInnerProductSpace
open GD

namespace Lower

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Safe (G : Pr ℝ E → ℝ) (g : Pr ℝ E → Pr ℝ E) (Mo η c : ℝ) : ℝ → List ℝ → Pr ℝ E → Prop
  | _, [], p => c ≤ G p
  | τ, h :: l, p => (p.fst < -η → h ≤ τ) ∧ ∀ b, 0 ≤ b → b ≤ Mo → (-η ≤ p.fst → b = 0) →
      Safe G g Mo η c (if p.fst < -η then τ - h else τ) l (p - h • g p + pr (h * b) 0)

theorem safe_run {G : Pr ℝ E → ℝ} {g : Pr ℝ E → Pr ℝ E} {Mo η c : ℝ} (hM : 0 ≤ Mo) (l : List ℝ) :
    ∀ (τ : ℝ) (p : Pr ℝ E), Safe G g Mo η c τ l p → c ≤ G (run g p l) := by
  induction l with
  | nil => intro τ p h; exact h
  | cons t l ih =>
    intro τ p h
    have := ih _ _ (h.2 0 le_rfl hM fun _ => rfl)
    have e : p - t • g p + (pr (t * 0) 0 : Pr ℝ E) = p - t • g p := by
      apply pr_ext <;> simp
    rw [e] at this
    exact this

/-! ### One more ramp and wall in front of a given function -/

noncomputable def outF (m ρ A : ℝ) (N : ℕ) (γ d η : ℝ) (G : Pr ℝ E → ℝ) (p : Pr ℝ (Pr ℝ E)) : ℝ :=
  m * ramp ρ p.fst + A * wF N (-p.fst - d) (p.snd.fst + η) + γ * ramp (d / 4) (-p.fst - d / 2)
    + G p.snd

noncomputable def outG (m ρ A : ℝ) (N : ℕ) (γ d η : ℝ) (g : Pr ℝ E → Pr ℝ E) (p : Pr ℝ (Pr ℝ E)) :
    Pr ℝ (Pr ℝ E) :=
  pr (m * ramp' ρ p.fst - A * wU N (-p.fst - d) (p.snd.fst + η)
    - γ * ramp' (d / 4) (-p.fst - d / 2)) (g p.snd + pr (-(A * wZ N (-p.fst - d) (p.snd.fst + η))) 0)

section
variable {m ρ A γ d η : ℝ} {N : ℕ} {G : Pr ℝ E → ℝ} {g : Pr ℝ E → Pr ℝ E}

theorem out_step (x : ℝ) (q : Pr ℝ E) (h b : ℝ) :
    (pr x q : Pr ℝ (Pr ℝ E)) - h • outG m ρ A N γ d η g (pr x q) + pr (h * b) 0
      = pr (x - h * (m * ramp' ρ x - A * wU N (-x - d) (q.fst + η) - γ * ramp' (d / 4) (-x - d / 2))
          + h * b) (q - h • g q + pr (h * (A * wZ N (-x - d) (q.fst + η))) 0) := by
  apply pr_ext
  · simp [outG]
  · apply pr_ext
    · simp [outG]; ring
    · simp [outG]

theorem cvx_out (hm : 0 ≤ m) (hρ : 0 < ρ) (hA : 0 ≤ A) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hd : 0 < d)
    {L M : ℝ} (hL : 0 ≤ L) (hG : Cvx G g L) (hM : ∀ p, ‖g p‖ ≤ M) :
    ∃ L' M', 0 ≤ L' ∧ Cvx (outF m ρ A N γ d η G) (outG m ρ A N γ d η g) L' ∧
      ∀ p, ‖outG m ρ A N γ d η g p‖ ≤ M' := by
  obtain ⟨K, hK, hb, hl⟩ := w_bounds hN
  have hd4 : 0 < d / 4 := by positivity
  refine ⟨(m * (1 / ρ) + A * (K * 2) + γ * (1 / (d / 4))) + (L + A * (K * 2)),
    (m + A * K + γ) + (M + A * K), by positivity, ⟨fun p q => ?_, fun p q => ?_⟩, fun p => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (ramp_sub hρ p.fst q.fst) hm
    have h2 := mul_le_mul_of_nonneg_left (w_sub hN (-p.fst - d) (p.snd.fst + η) (-q.fst - d)
      (q.snd.fst + η)) hA
    have h3 := mul_le_mul_of_nonneg_left (ramp_sub hd4 (-p.fst - d / 2) (-q.fst - d / 2)) hγ
    have h4 := hG.sub p.snd q.snd
    simp only [outF, outG, pr_inner, re_inner, pr_fst, pr_snd, fst_sub', snd_sub',
      inner_add_left, inner_zero_left] at h4 ⊢
    linarith
  · have a1 := norm_fst_le' (p - q)
    have a2 := (norm_fst_le' (p - q).snd).trans (norm_snd_le' (p - q))
    have a3 := norm_snd_le' (p - q)
    simp only [fst_sub', snd_sub', Real.norm_eq_abs] at a1 a2 a3
    have h1 := ramp'_lip hρ p.fst q.fst
    have h3 := ramp'_lip hd4 (-p.fst - d / 2) (-q.fst - d / 2)
    obtain ⟨h2, h4⟩ := hl (-p.fst - d) (p.snd.fst + η) (-q.fst - d) (q.snd.fst + η)
    rw [show -p.fst - d / 2 - (-q.fst - d / 2) = -(p.fst - q.fst) by ring, abs_neg] at h3
    rw [show -p.fst - d - (-q.fst - d) = -(p.fst - q.fst) by ring, abs_neg,
      show p.snd.fst + η - (q.snd.fst + η) = p.snd.fst - q.snd.fst by ring] at h2 h4
    have h5 := hG.lip p.snd q.snd
    set D := ‖p - q‖
    have hD : 0 ≤ D := norm_nonneg _
    have h2' : |wU N (-p.fst - d) (p.snd.fst + η) - wU N (-q.fst - d) (q.snd.fst + η)|
        ≤ K * 2 * D := h2.trans (by nlinarith)
    have h4' : |wZ N (-p.fst - d) (p.snd.fst + η) - wZ N (-q.fst - d) (q.snd.fst + η)|
        ≤ K * 2 * D := h4.trans (by nlinarith)
    have e : outG m ρ A N γ d η g p - outG m ρ A N γ d η g q = pr
        (m * (ramp' ρ p.fst - ramp' ρ q.fst)
          - A * (wU N (-p.fst - d) (p.snd.fst + η) - wU N (-q.fst - d) (q.snd.fst + η))
          - γ * (ramp' (d / 4) (-p.fst - d / 2) - ramp' (d / 4) (-q.fst - d / 2)))
        ((g p.snd - g q.snd) + pr (-(A * (wZ N (-p.fst - d) (p.snd.fst + η)
          - wZ N (-q.fst - d) (q.snd.fst + η)))) 0) := by
      apply pr_ext
      · simp [outG]; ring
      · apply pr_ext
        · simp [outG]; ring
        · simp [outG]
    rw [e, add_mul]
    refine (norm_mk_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [add_mul, abs_mul γ, abs_of_nonneg hγ, mul_assoc γ]
      refine add_le_add ((abs_sub _ _).trans ?_) ?_
      · rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hA, add_mul, mul_assoc m,
          mul_assoc A]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) hm
        · exact mul_le_mul_of_nonneg_left h2' hA
      · exact mul_le_mul_of_nonneg_left (h3.trans (by gcongr)) hγ
    · refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add (h5.trans (by gcongr)) ((norm_mk_le _ _).trans ?_)
      rw [norm_zero, add_zero, norm_neg, norm_mul, Real.norm_of_nonneg hA, Real.norm_eq_abs,
        mul_assoc A]
      exact mul_le_mul_of_nonneg_left h4' hA
  · obtain ⟨b1, b2⟩ := hb (-p.fst - d) (p.snd.fst + η)
    have c1 := wU_nonneg (N := N) (-p.fst - d) (p.snd.fst + η)
    have c2 := wZ_nonneg (N := N) (-p.fst - d) (p.snd.fst + η)
    have r1 := ramp'_nonneg ρ p.fst
    have r2 := ramp'_le ρ p.fst
    have r3 := ramp'_nonneg (d / 4) (-p.fst - d / 2)
    have r4 := ramp'_le (d / 4) (-p.fst - d / 2)
    refine (norm_mk_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add (hM _)
      ((norm_mk_le _ _).trans ?_))))
    · rw [Real.norm_eq_abs, abs_le]
      have i1 := mul_le_mul_of_nonneg_left b1 hA
      have i2 := mul_nonneg hA c1
      have i3 := mul_le_mul_of_nonneg_left r2 hm
      have i4 := mul_nonneg hm r1
      have i5 := mul_le_mul_of_nonneg_left r4 hγ
      have i6 := mul_nonneg hγ r3
      have i7 := mul_nonneg hA hK.le
      constructor <;> linarith
    · rw [norm_zero, add_zero, norm_neg, norm_mul, Real.norm_of_nonneg hA,
        Real.norm_of_nonneg c2]
      exact mul_le_mul_of_nonneg_left b2 hA

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem outF_ge (hm : 0 ≤ m) (hρ : 0 < ρ) (hA : 0 ≤ A) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hd : 0 < d)
    (p : Pr ℝ (Pr ℝ E)) : m * ramp ρ p.fst + G p.snd ≤ outF m ρ A N γ d η G p := by
  have h1 := mul_nonneg hm (ramp_nonneg hρ p.fst)
  have h2 := mul_nonneg hA (wF_nonneg hN (-p.fst - d) (p.snd.fst + η))
  have h3 := mul_nonneg hγ (ramp_nonneg (by positivity : 0 < d / 4) (-p.fst - d / 2))
  unfold outF; linarith

/-- After the turn the old coordinate stays in `[-d, 0]` and the inner function plays its game. -/
theorem post (hm : 0 ≤ m) (hρ : 0 < ρ) (hA : 0 ≤ A) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hd : 0 < d)
    (hγd : γ ≤ d / 4) {B Mo ηo c : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u z, A * wU N u z ≤ B ∧ A * wZ N u z ≤ B)
    (hdo : d ≤ ηo) (l : List ℝ) (h0 : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) :
    ∀ (τ τo x : ℝ) (q : Pr ℝ E), 0 ≤ τ → -d ≤ x → max x (-d / 4) + B * τ ≤ 0 →
      Safe G g B η c τ l q →
      Safe (outF m ρ A N γ d η G) (outG m ρ A N γ d η g) Mo ηo c τo l (pr x q) := by
  induction l with
  | nil =>
    intro τ τo x q _ _ _ hs
    have := outF_ge (A := A) (η := η) (G := G) hm hρ hA hN hγ hd (pr x q)
    have h1 := mul_nonneg hm (ramp_nonneg hρ x)
    simp only [pr_fst, pr_snd] at this
    exact le_trans hs (by linarith)
  | cons t l ih =>
    intro τ τo x q hτ hx hxτ hs
    obtain ⟨ht, ht1⟩ := h0 t (by simp)
    have hBτ := mul_nonneg hB0 hτ
    have hx0 : x ≤ 0 := by linarith [le_max_left x (-d / 4)]
    refine ⟨fun h => by simp only [pr_fst] at h; linarith, fun b hb hbM hb0 => ?_⟩
    have hb' : b = 0 := hb0 (by simp only [pr_fst]; linarith)
    subst hb'
    rw [out_step, ramp'_of_nonpos hρ hx0]
    have r1 := ramp'_nonneg (d / 4) (-x - d / 2)
    have r2 := ramp'_le (d / 4) (-x - d / 2)
    have w1 := mul_nonneg hA (wU_nonneg (N := N) (-x - d) (q.fst + η))
    have w2 := mul_nonneg hA (wZ_nonneg (N := N) (-x - d) (q.fst + η))
    obtain ⟨b1, b2⟩ := hB (-x - d) (q.fst + η)
    have hr : x + t * (γ * ramp' (d / 4) (-x - d / 2)) ≤ max x (-d / 4) := by
      rcases le_or_gt (-d / 2) x with h | h
      · rw [ramp'_of_nonpos (by positivity) (by linarith)]
        simp
      · refine le_trans ?_ (le_max_right _ _)
        have : t * (γ * ramp' (d / 4) (-x - d / 2)) ≤ 1 * (d / 4 * 1) := by gcongr
        linarith
    have hr0 : 0 ≤ t * (γ * ramp' (d / 4) (-x - d / 2)) := by positivity
    obtain ⟨s1, s2⟩ := hs
    have s3 := s2 (A * wZ N (-x - d) (q.fst + η)) w2 b2 fun h => by
      rw [(w_flat hN (by linarith) (by linarith)).2.2, mul_zero]
    have hw := mul_nonneg ht w1
    by_cases hq : q.fst < -η
    · rw [ite_eq_left hq] at s3
      have h1 := s1 hq
      have hw2 := mul_le_mul_of_nonneg_left b1 ht
      refine ih (fun t ht => h0 t (by simp [ht])) (τ - t) _ _ _ (by linarith) (by linarith) ?_ s3
      have h2 : x - t * (m * 0 - A * wU N (-x - d) (q.fst + η) - γ * ramp' (d / 4) (-x - d / 2))
          + t * 0 ≤ max x (-d / 4) + B * t := by linarith
      have h3 : max (x - t * (m * 0 - A * wU N (-x - d) (q.fst + η)
          - γ * ramp' (d / 4) (-x - d / 2)) + t * 0) (-d / 4) ≤ max x (-d / 4) + B * t :=
        max_le h2 ((le_max_right x _).trans (by linarith [mul_nonneg hB0 ht]))
      linarith
    · rw [ite_eq_right hq] at s3
      have hf := (w_flat hN (u := -x - d) (z := q.fst + η) (by linarith) (by linarith)).2.1
      rw [hf]
      refine ih (fun t ht => h0 t (by simp [ht])) τ _ _ _ hτ (by linarith) ?_ s3
      have h3 : max (x - t * (m * 0 - A * 0 - γ * ramp' (d / 4) (-x - d / 2)) + t * 0) (-d / 4)
          ≤ max x (-d / 4) := max_le (by linarith) (le_max_right _ _)
      linarith

end

/-! ### The payoff skips small steps -/

theorem pay_skip {κ m r : ℝ} {ms : List ℝ} (hm : 0 ≤ m) (l l' : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t)
    (hr : κ ≤ r) (hs : m * l.sum < κ) (hp : 0 < pay κ (m :: ms) r (l ++ l')) :
    pay κ (m :: ms) r (l ++ l') = pay κ (m :: ms) (r - m * l.sum) l' ∧ κ ≤ r - m * l.sum := by
  induction l generalizing r with
  | nil => simp [hr]
  | cons t l ih =>
    have ht := hl t (by simp)
    have hl' : 0 ≤ l.sum := List.sum_nonneg fun s hs => hl s (by simp [hs])
    have h1 := mul_nonneg hm ht
    have h2 := mul_nonneg hm hl'
    rw [List.sum_cons, mul_add] at hs
    simp only [List.cons_append, pay] at hp ⊢
    split_ifs at hp ⊢ with h3 h4
    · obtain ⟨i1, i2⟩ := ih (fun s hs => hl s (by simp [hs])) (by linarith) (by linarith) hp
      rw [List.sum_cons, mul_add, ← sub_sub]
      exact ⟨i1, i2⟩
    · linarith
    · exact absurd hp (lt_irrefl _)

end Lower
