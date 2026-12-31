import LeanCertificates.Lower.Timer

/-! # Gradient descent on the wall performs one turn -/

open scoped RealInnerProductSpace
open GD

namespace Lower

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem TurnI.sT {N : ℕ} {A R Z η γ m σ ω u₁ a₁ T₀ E₀ u₀ s u z g₁ : ℝ} (hu : 0 < u₁) (ha : 0 < a₁)
    (hγ : 0 < γ) (i : TurnI N A R Z η γ g₁ m σ ω u₁ a₁ T₀ E₀ u₀ s u z) : s ≤ T₀ := by
  have h1 := i.time
  have h2 := i.upos
  have : 0 ≤ left γ u₁ a₁ u := by
    unfold left; have := le_min h2.le hu.le; positivity
  linarith

theorem turning {m ρ d ηo Mo B τi c ρi mi : ℝ} {G : Pr ℝ E → ℝ} {g : Pr ℝ E → Pr ℝ E}
    {N : ℕ} {A R Z η γ K σ ω u₁ a₁ T₀ E₀ u₀ g₁ : ℝ} (hg₁ : γ + Mo ≤ g₁)
    (hc : TurnC N A R Z η γ g₁ mi K σ ω u₁ a₁ T₀) (_ : 0 ≤ ω)
    (hm : 0 ≤ m) (hρ : 0 < ρ) (hρi : 0 < ρi) (hd : 0 < d) (hγd : γ ≤ d / 4) (hdo : d ≤ ηo)
    (hB0 : 0 ≤ B) (hB : ∀ u z, A * wU N u z ≤ B ∧ A * wZ N u z ≤ B)
    (hτi : 0 ≤ τi) (hBτ : B * τi ≤ d / 4) (hRN : R ≤ N) (hRη : R ≤ N * η)
    (hshape : ∀ y, 0 ≤ y → g (pr y 0) = pr (mi * ramp' ρi y) 0)
    (hΔρ : (T₀ + K * (T₀ + σ)) * mi ≤ ρi) (hex : ω + K * (T₀ + σ) * g₁ ≤ d / 2)
    (hE : E₀ + ω * (1 + (R / η) ^ 2) * (u₀ + 1 + g₁)
      + C₁ R Z η g₁ mi * (T₀ + K * (T₀ + σ)) ≤ Z ^ 2)
    {h₀ : List ℝ} (h0 : ∀ t ∈ h₀, 0 ≤ t ∧ t ≤ 1) (hlong : T₀ < h₀.sum)
    (hgood : ∀ mid t rest, h₀ = mid ++ t :: rest → mid.sum ≤ T₀ → t ≤ K * (mid.sum + σ))
    (hin : ∀ mid l, h₀ = mid ++ l → mid.sum ≤ T₀ + K * (T₀ + σ) → ∀ u' y', 0 ≤ y' → -(d / 2) ≤ u' →
      u' ≤ 0 → |(N / (N + 2) : ℝ) * u' ^ 2 + (y' + η) ^ 2 - E₀|
        ≤ ω * (1 + (R / η) ^ 2) * (u₀ - u') + C₁ R Z η g₁ mi * mid.sum →
      Safe G g B η c τi l (pr y' 0)) :
    ∀ (l mid : List ℝ) (u y τ' : ℝ), h₀ = mid ++ l → 0 ≤ y →
      T₀ + K * (T₀ + σ) ≤ τ' + mid.sum →
      TurnI N A R Z η γ g₁ mi σ ω u₁ a₁ T₀ E₀ u₀ mid.sum u (y + η) →
      Safe (outF m ρ A N γ d η G) (outG m ρ A N γ d η g) Mo ηo c τ' l (pr (-u - d) (pr y 0)) := by
  have hN := hc.N1
  have hA := hc.A0
  have hη := hc.η0
  have hγ := hc.γ0
  have hK := hc.K0
  have hσ := hc.σ0
  have hmi := hc.m0
  intro l
  induction l with
  | nil =>
    intro mid u y τ' hh _ _ i
    have := i.sT hc.u0 hc.a0 hγ
    rw [List.append_nil] at hh
    rw [hh] at hlong; linarith
  | cons t l ih =>
    intro mid u y τ' hh hy hτ' i
    have hsT := i.sT hc.u0 hc.a0 hγ
    have hs0 := i.s0
    have hu := i.upos
    obtain ⟨ht, ht1⟩ := h0 t (by rw [hh]; simp)
    have htK := hgood mid t l hh hsT
    have htT : t ≤ K * (T₀ + σ) := htK.trans (by gcongr)
    refine ⟨fun _ => by linarith, fun b hb hbM _ => ?_⟩
    have hz : 0 < y + η := by linarith
    have huN : u ≤ N := i.uR.trans hRN
    have huz : u ≤ N * (y + η) := i.uR.trans (hRη.trans (by gcongr; linarith))
    rw [out_step, ramp'_of_nonpos hρ (by linarith), show -(-u - d) - d = u by ring,
      show -(-u - d) - d / 2 = u + d / 2 by ring, ramp'_of_ge (by positivity) (by linarith),
      show (pr y (0 : E) : Pr ℝ E).fst = y from rfl, wU_eq hN hu.le huN hz huz, wZ_eq hN hu.le huN hz huz, hshape y hy]
    set a := A * u * (u / (y + η)) ^ N with ha
    set f := mi * ramp' ρi y with hf
    have hr0 := ramp'_nonneg ρi y
    have hr1 := ramp'_le ρi y
    have hf0 : 0 ≤ f := by positivity
    have hfm : f ≤ mi := by rw [hf]; exact mul_le_of_le_one_right hmi hr1
    set u' := u - t * (a + (γ + b)) with hu'
    set y' := y + t * a * (N / (N + 2)) * (u / (y + η)) - t * f with hy'
    have ha0 : 0 < a := by positivity
    have hy'0 : 0 ≤ y' := by
      have h1 : t * f ≤ y := by
        have h2 : ramp' ρi y ≤ y / ρi := by
          unfold ramp'; exact max_le (by positivity) (min_le_right _ _)
        have h3 : t * mi ≤ ρi := by
          refine le_trans ?_ hΔρ
          gcongr
          linarith [hs0.trans hsT]
        calc t * f ≤ t * (mi * (y / ρi)) := by rw [hf]; gcongr
          _ = (t * mi) * y / ρi := by ring
          _ ≤ ρi * y / ρi := by gcongr
          _ = y := by field_simp
      have h2 : 0 ≤ t * a * (N / (N + 2)) * (u / (y + η)) := by positivity
      rw [hy']; linarith
    have e : (pr (-u - d - t * (m * 0 - A * (u * (u / (y + η)) ^ N) - γ * 1) + t * b)
        (pr y 0 - t • pr f 0 + pr (t * (A * (N / (N + 2) * (u * (u / (y + η)) ^ N * (u / (y + η)))))) 0)
          : Pr ℝ (Pr ℝ E)) = pr (-u' - d) (pr y' 0) := by
      apply pr_ext
      · simp only [pr_fst]; rw [hu', ha]; ring
      · apply pr_ext
        · simp only [pr_fst, pr_snd, fst_add', fst_sub', fst_smul', smul_eq_mul]
          rw [hy', ha]; ring
        · simp
    rw [e]
    obtain ⟨-, s2, s3, s4⟩ := turn_step hc i ht htK (g := γ + b) (by linarith) (by linarith) hf0 hfm
      ha hu' (z' := y' + η) (by rw [hy']; ring) (by linarith) hE
    have hsum : (mid ++ [t]).sum = mid.sum + t := by simp
    have hh' : h₀ = (mid ++ [t]) ++ l := by rw [hh]; simp
    rcases lt_or_ge 0 u' with h1 | h1
    · have := s4 h1
      rw [← hsum] at this
      refine ih (mid ++ [t]) u' y' _ hh' hy'0 ?_ this
      rw [hsum]
      split_ifs <;> linarith
    · refine post hm hρ hA.le hN hγ.le hd hγd hB0 hB hdo l (fun s hs => h0 s (by rw [hh]; simp [hs]))
        τi _ _ _ hτi (by linarith) ?_ (hin (mid ++ [t]) l hh' (by rw [hsum]; linarith) u' y' hy'0
          (by linarith) h1 (by rw [hsum]; exact s3))
      have : max (-u' - d) (-d / 4) ≤ -d / 4 := max_le (by linarith) le_rfl
      linarith

end Lower
