import LeanCertificates.Lower.Turning

/-! # Every ramp chain is realized by a convex function: `Realize` -/

open scoped RealInnerProductSpace
open GD

namespace Lower

/-- The schedule property `Q` is enforced by tests costing at most `B`. -/
def Testable (Γ B : ℝ) (Q : List ℝ → Prop) : Prop :=
  ∃ w, Local w ∧ (∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → -B ≤ w h) ∧
    ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → w h < Γ → Q h

structure IsTimer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ ε e ρ Mo η τ : ℝ) (ms : List ℝ) (Q : List ℝ → Prop) (G : Pr ℝ E → ℝ)
    (g : Pr ℝ E → Pr ℝ E) (L M : ℝ) : Prop where
  L0 : 0 ≤ L
  cvx : Cvx G g L
  bdd : ∀ p, ‖g p‖ ≤ M
  nonneg : ∀ p, 0 ≤ G p
  shapeF : ∀ y, 0 ≤ y → G (pr y 0) = ms.headD 0 * ramp ρ y
  shape : ∀ y, 0 ≤ y → g (pr y 0) = pr (ms.headD 0 * ramp' ρ y) 0
  suffix : ∀ a b, Q (a ++ b) → Q b
  perf : ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → h.sum ≤ 1 → Q h → ∀ r r', κ ≤ r → |r' - r| ≤ e →
    0 < pay κ ms r h → Safe G g Mo η (pay κ ms r h - ε) τ h (pr r' 0)

def HasTimer (κ : ℝ) (ms : List ℝ) : Prop := ∀ Γ, 0 ≤ Γ → ∀ ε > 0, ∃ e ρ : ℝ, 0 < e ∧ 0 < ρ ∧
  ∀ Mo η τ : ℝ, 0 ≤ Mo → 0 < η → 0 < τ →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (G : Pr ℝ E → ℝ) (g : Pr ℝ E → Pr ℝ E) (L M : ℝ) (Q : List ℝ → Prop),
      IsTimer κ ε e ρ Mo η τ ms Q G g L M ∧ Testable Γ ms.length Q

theorem hasTimer_nil (κ : ℝ) : HasTimer κ [] := by
  refine fun Γ _ ε _ => ⟨1, 1, one_pos, one_pos, fun Mo η τ _ _ _ => ⟨ℝ, inferInstance, inferInstance,
    inferInstance, fun _ => 0, fun _ => 0, 0, 0, fun _ => True, ⟨le_rfl, Cvx.zero, by simp, by simp,
      by simp, fun y _ => ?_, fun _ _ _ => trivial, fun h _ _ _ r r' _ _ hp => ?_⟩,
      ⟨_, Local.zero, by simp, fun _ _ _ _ => trivial⟩⟩⟩
  · apply pr_ext <;> simp
  · cases h <;> simp [pay] at hp

theorem exit_close {κ e η μ R k u₀ u' z d : ℝ} (hκ : 0 < κ) (_ : 0 < e) (hη : 0 < η)
    (hη1 : η ≤ κ / 8) (hη2 : η ≤ e / 16) (hμ : μ ≤ κ * e / 96) (hk1 : k ≤ 1) (hk0 : 0 ≤ k)
    (hkR : (1 - k) * R ^ 2 ≤ μ) (hu0 : κ / 2 ≤ u₀) (hu1 : u₀ ≤ R) (hd : 0 < d) (hdη : d ≤ η)
    (h1 : -(d / 2) ≤ u') (h2 : u' ≤ 0) (hz : η ≤ z)
    (h : |k * u' ^ 2 + z ^ 2 - (k * u₀ ^ 2 + η ^ 2)| ≤ 2 * μ) : |z - u₀| ≤ e / 8 := by
  have a1 : (1 - k) * u₀ ^ 2 ≤ μ := le_trans (by gcongr; linarith) hkR
  have a2 : k * u' ^ 2 ≤ η ^ 2 := by
    have : u' ^ 2 ≤ η ^ 2 := by nlinarith
    nlinarith [sq_nonneg u']
  have a3 : 0 ≤ k * u' ^ 2 := by positivity
  have a4 : 0 ≤ (1 - k) * u₀ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a5 : η ^ 2 ≤ κ * e / 128 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le.1 h
  have hs : 0 < z + u₀ := by linarith
  have c1 : |z - u₀| * (z + u₀) ≤ κ * e / 16 := by
    have : |z - u₀| * (z + u₀) = |(z - u₀) * (z + u₀)| := by rw [abs_mul, abs_of_pos hs]
    rw [this, abs_le]
    constructor <;> nlinarith
  have c2 : |z - u₀| * (κ / 2) ≤ |z - u₀| * (z + u₀) := by gcongr; linarith
  have c3 : |z - u₀| * (κ / 2) ≤ (e / 8) * (κ / 2) := by linarith
  exact le_of_mul_le_mul_right c3 (by positivity)

set_option maxHeartbeats 4000000 in
theorem hasTimer_cons {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) {ms : List ℝ} (hms : ∀ x ∈ ms, 0 < x)
    (ih : HasTimer κ ms) : HasTimer κ (m :: ms) := by
  intro Γ hΓ ε hε
  obtain ⟨ei, ρi, hei, hρi, hin⟩ := ih (Γ + 1) (by linarith) ε hε
  set mi := ms.headD 0 with hmi
  have hmi0 : 0 ≤ mi := by
    cases ms with
    | nil => simp [hmi]
    | cons a l => simpa [hmi] using (hms a (by simp)).le
  set e := min (ei / 4) (min (κ / 4) (ε / (4 * m))) with he
  have he0 : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have he1 : e ≤ ei / 4 := min_le_left _ _
  have he2 : e ≤ κ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ ε / (4 * m) := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := min (κ / 4) (ε / (2 * m)) with hρdef
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : ρ ≤ κ / 4 := min_le_left _ _
  have hρ2 : ρ ≤ ε / (2 * m) := min_le_right _ _
  refine ⟨e, ρ, he0, hρ0, fun Mo ηo τo hMo hηo hτo => ?_⟩
  set η := min 1 (min (κ / 8) (ei / 16)) with hη
  have hη0 : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ κ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ei / 16 := (min_le_right _ _).trans (min_le_right _ _)
  set d := min η ηo with hd
  have hd0 : 0 < d := lt_min hη0 hηo
  have hdη : d ≤ η := min_le_left _ _
  have hdo : d ≤ ηo := min_le_right _ _
  set γ := d / 4 with hγ
  have hγ0 : 0 < γ := by positivity
  set g₁ := γ + Mo with hg₁
  have hg10 : 0 < g₁ := by positivity
  set R := m + 2 with hR
  have hR1 : 1 ≤ R := by linarith
  set Z := R + 2 with hZ
  have hZ0 : 0 < Z := by linarith
  set d₀ := min 1 (κ / m) with hd₀
  have hd₀0 : 0 < d₀ := lt_min one_pos (by positivity)
  obtain ⟨C, hC1, hclk⟩ := clocks hd₀0 (min_le_left _ _) (by positivity : 0 ≤ Γ + ms.length)
  set μ := min 1 (κ * ei / 96) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμ2 : μ ≤ κ * ei / 96 := min_le_right _ _
  set P₁ := (1 + (R / η) ^ 2) * (R + 2 + g₁) with hP₁
  have hP0 : 0 ≤ P₁ := by positivity
  set P₂ := C₁ R Z η g₁ mi with hP₂
  have hP20 : 0 ≤ P₂ := by rw [hP₂]; unfold C₁; positivity
  set S := 1 + P₁ + P₂ + g₁ + mi with hS
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  set Y := min μ (min (d / 2) (min ρi (min (κ / 2) (min (ei / 16) τo)))) with hY
  have hY0 : 0 < Y := by
    refine lt_min hμ0 (lt_min ?_ (lt_min hρi (lt_min ?_ (lt_min ?_ hτo)))) <;> positivity
  have hY1 : Y ≤ μ := min_le_left _ _
  have hY2 : Y ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hY3 : Y ≤ ρi := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hY4 : Y ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hY5 : Y ≤ ei / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hY6 : Y ≤ τo := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set θ := min 1 (Y / S) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθS : θ * S ≤ Y := by
    have : θ ≤ Y / S := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have th : ∀ x, 0 ≤ x → x ≤ S → θ * x ≤ Y := fun x _ h =>
    (mul_le_mul_of_nonneg_left h hθ0.le).trans hθS
  clear_value e ρ η d g₁ Z d₀ μ P₁ P₂ S Y θ
  obtain ⟨N, n, A, ω, u₁, a₁, T₀, hn, hNs, hc, hω0, hωθ, hT0, hΔ, hTτ, hslope⟩ :=
    turn_params (C := C) (Ns := R + R / η + 2 * R ^ 2 / μ) (m := mi) hR1 hZ0 hη0 hγ0
      (by linarith : γ ≤ g₁) hmi0 hC1 hθ0 (by rw [hθ]; exact min_le_left _ _)
  set τ₀ := 1 / (C * n) with hτ₀
  set σ := τ₀ * (1 / 2) ^ n with hσ
  set K := C * √n with hK
  set Δ := T₀ + K * (T₀ + σ) with hΔdef
  have hN1 := hc.N1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hR0 : 0 < R := by linarith
  have q1 : 0 ≤ R / η := by positivity
  have q2 : 0 ≤ 2 * R ^ 2 / μ := by positivity
  have hRN : R ≤ N := by linarith
  have hRη : R ≤ N * η := by
    have : R / η ≤ N := by linarith
    rwa [div_le_iff₀ hη0] at this
  have hRμ : 2 * R ^ 2 ≤ μ * N := by
    have : 2 * R ^ 2 / μ ≤ N := by linarith
    rw [div_le_iff₀ hμ0] at this; linarith
  have hΔ0 : 0 ≤ Δ := by
    have := hc.K0; have := hc.σ0; positivity
  obtain ⟨w, w1, w2, w3⟩ := hclk n hn
  obtain ⟨Kw, hKw, hKb, -⟩ := w_bounds hN1
  set B := A * Kw with hB
  have hB0 : 0 < B := mul_pos hc.A0 hKw
  have hBb : ∀ u z, A * wU N u z ≤ B ∧ A * wZ N u z ≤ B := fun u z =>
    ⟨mul_le_mul_of_nonneg_left (hKb u z).1 hc.A0.le, mul_le_mul_of_nonneg_left (hKb u z).2 hc.A0.le⟩
  set τi := d / (4 * B) with hτi
  have hτi0 : 0 < τi := by positivity
  have hBτ : B * τi ≤ d / 4 := le_of_eq (by rw [hτi]; field_simp)
  obtain ⟨E, i1, i2, i3, G, g, L, M, Q, ht, ⟨v, v1, v2, v3⟩⟩ := hin B η τi hB0.le hη0 hτi0
  obtain ⟨L', M', hL', hcvx, hbdd⟩ := cvx_out (m := m) (ρ := ρ) (A := A) (γ := γ) (d := d) (η := η)
    hm.le hρ0 hc.A0.le hN1 hγ0.le hd0 ht.L0 ht.cvx ht.bdd
  have : FiniteDimensional ℝ (Pr ℝ E) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm
  have hd4 : 0 < d / 4 := by positivity
  have hzero : g (pr 0 0) = 0 := by
    rw [ht.shape 0 le_rfl, ramp'_of_nonpos hρi le_rfl, mul_zero]; rfl
  -- on the ramp nothing else is active
  have onramp : ∀ x, 0 ≤ x → outG m ρ A N γ d η g (pr x 0) = pr (m * ramp' ρ x) 0 := by
    intro x hx
    obtain ⟨-, f2, f3⟩ := w_flat hN1 (u := -x - d) (z := (0 : ℝ) + η) (by linarith) (by linarith)
    unfold outG
    simp only [pr_fst, pr_snd, fst_zero']
    rw [f2, f3, ramp'_of_nonpos hd4 (by linarith), show (0 : Pr ℝ E) = pr 0 0 from rfl, hzero]
    apply pr_ext
    · simp
    · apply pr_ext <;> simp
  refine ⟨Pr ℝ E, inferInstance, inferInstance, inferInstance, outF m ρ A N γ d η G,
    outG m ρ A N γ d η g, L', M', fun h => Q h ∧ Good d₀ τ₀ σ K h,
    ⟨hL', hcvx, hbdd, fun p => ?_, fun y hy => ?_, onramp, fun a b hq => ?_, ?_⟩, ?_⟩
  · exact le_trans (add_nonneg (mul_nonneg hm.le (ramp_nonneg hρ0 _)) (ht.nonneg _))
      (outF_ge hm.le hρ0 hc.A0.le hN1 hγ0.le hd0 p)
  · obtain ⟨f1, -, -⟩ := w_flat hN1 (u := -y - d) (z := (0 : ℝ) + η) (by linarith) (by linarith)
    unfold outF
    simp only [pr_fst, pr_snd, fst_zero']
    rw [f1, ramp_of_nonpos (s := -y - d / 2) (by linarith), show (0 : Pr ℝ E) = pr 0 0 from rfl, ht.shapeF 0 le_rfl,
      ramp_of_nonpos le_rfl]
    simp
  · refine ⟨ht.suffix a b hq.1, fun pre μ rest hb hμ => hq.2 (a ++ pre) μ rest (by simp [hb]) hμ⟩
  · -- performance
    intro h
    induction h with
    | nil =>
      intro _ _ _ r r' hr hrr hp
      have h1 := outF_ge (A := A) (η := η) (G := G) hm.le hρ0 hc.A0.le hN1 hγ0.le hd0
        (pr r' 0 : Pr ℝ (Pr ℝ E))
      have h2 := mul_le_mul_of_nonneg_left (ramp_ge hρ0 r') hm.le
      have h3 := ht.nonneg (0 : Pr ℝ E)
      have h4 := (abs_le.1 hrr).1
      have h5 : m * e ≤ ε / 4 := by
        calc m * e ≤ m * (ε / (4 * m)) := by gcongr
          _ = _ := by field_simp
      have h6 : m * ρ ≤ ε / 2 := by
        calc m * ρ ≤ m * (ε / (2 * m)) := by gcongr
          _ = _ := by field_simp
      have h7 : m * (r - e) ≤ m * r' := by gcongr; linarith
      simp only [pr_fst, pr_snd] at h1
      show m * r - ε ≤ _
      linarith
    | cons t h ihh =>
      intro h0 hs hQ r r' hr hrr hp
      have ht0 := h0 t (by simp)
      have h0' : ∀ s ∈ h, 0 ≤ s := fun s hs => h0 s (by simp [hs])
      have hsum0 := List.sum_nonneg h0'
      rw [List.sum_cons] at hs
      obtain ⟨hr1, hr2⟩ := abs_le.1 hrr
      have hr'0 : 3 * κ / 4 ≤ r' := by linarith
      refine ⟨fun h => by simp only [pr_fst] at h; linarith, fun b _ _ hb => ?_⟩
      have hb0 : b = 0 := hb (by simp only [pr_fst]; linarith)
      subst hb0
      have hstep : (pr r' 0 : Pr ℝ (Pr ℝ E)) - t • outG m ρ A N γ d η g (pr r' 0) + pr (t * 0) 0
          = pr (r' - m * t) 0 := by
        rw [onramp r' (by linarith), ramp'_of_ge hρ0 (by linarith)]
        apply pr_ext
        · simp; ring
        · simp
      rw [hstep, ite_eq_right (by simp only [pr_fst]; linarith)]
      have hQ' : Q h ∧ Good d₀ τ₀ σ K h := ⟨ht.suffix [t] h hQ.1, fun pre μ rest hb hμ =>
        hQ.2 (t :: pre) μ rest (by simp [hb]) hμ⟩
      simp only [pay] at hp ⊢
      split_ifs at hp ⊢ with c1 c2
      · refine ihh h0' (by linarith) hQ' (r - m * t) (r' - m * t) (by linarith) ?_ hp
        rw [sub_sub_sub_cancel_right]; exact hrr
      · -- crossing
        have htd : d₀ ≤ t := (by rw [hd₀]; exact min_le_right _ _ : d₀ ≤ κ / m).trans (by rw [div_le_iff₀ hm]; linarith)
        obtain ⟨g1, g2⟩ := hQ.2 [] t h rfl htd
        have hmt : m * t ≤ m := mul_le_of_le_one_right hm.le (by linarith only [hs, hsum0])
        set u₀ := m * t - r' - d with hu₀
        have hu0 : κ / 2 ≤ u₀ := by linarith
        have huR : u₀ ≤ R := by linarith
        have hu00 : 0 < u₀ := by linarith
        have hk1 : (N / (N + 2) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hk0 : (0 : ℝ) ≤ N / (N + 2) := by positivity
        have hθP1 : ω * (1 + (R / η) ^ 2) * (R + 2 + g₁) ≤ μ := by
          calc ω * (1 + (R / η) ^ 2) * (R + 2 + g₁) = ω * P₁ := by rw [hP₁]; ring
            _ ≤ θ * P₁ := by gcongr
            _ ≤ μ := (th P₁ hP0 (by rw [hS]; linarith)).trans hY1
        have hθP2 : P₂ * Δ ≤ μ := by
          calc P₂ * Δ ≤ P₂ * θ := by gcongr
            _ = θ * P₂ := by ring
            _ ≤ μ := (th P₂ hP20 (by rw [hS]; linarith)).trans hY1
        have hbase : ∀ v, v ≤ R + 1 + g₁ →
            ω * (1 + (R / η) ^ 2) * v ≤ μ := fun v hv =>
          le_trans (by gcongr; linarith) hθP1
        rw [show r' - m * t = -u₀ - d by rw [hu₀]; ring]
        refine turning (E₀ := N / (N + 2) * u₀ ^ 2 + η ^ 2) (u₀ := u₀) (ρi := ρi) (mi := mi)
          (Z := Z) (R := R) hg₁.ge hc hω0 hm.le hρ0 hρi hd0 le_rfl hdo hB0.le hBb hτi0.le hBτ hRN hRη
          ht.shape ?_ ?_ ?_ (h₀ := h) (fun s hs' => ⟨h0' s hs', ?_⟩) (hTτ.trans g1)
          (fun mid s rest e hmid => g2 mid s rest e (hmid.trans hTτ.le)) ?_ h [] u₀ 0 τo rfl le_rfl
          ?_ ?_
        · exact (mul_le_mul_of_nonneg_right hΔ hmi0).trans
            ((th mi hmi0 (by rw [hS]; linarith)).trans hY3)
        · have h1 : K * (T₀ + σ) ≤ θ := by linarith
          have h2 := th (1 + g₁) (by positivity) (by rw [hS]; linarith)
          have h3 : K * (T₀ + σ) * g₁ ≤ θ * g₁ := by gcongr
          linarith
        · have h1 := hbase (u₀ + 1 + g₁) (by linarith)
          have h2 : N / (N + 2) * u₀ ^ 2 ≤ R ^ 2 := by
            calc N / (N + 2) * u₀ ^ 2 ≤ 1 * R ^ 2 := by gcongr
              _ = _ := one_mul _
          have h3 : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
          have h4 : C₁ R Z η g₁ mi * (T₀ + K * (T₀ + σ)) ≤ μ := by rw [← hP₂]; exact hθP2
          have h5 : R ^ 2 + 3 ≤ Z ^ 2 := by rw [hZ]; nlinarith only [hR1]
          linarith only [h1, h2, h3, h4, h5, hμ1]
        · have := List.single_le_sum h0' s hs'; linarith
        · -- the inner function takes over
          intro mid l hml hmid u' y' hy' hu'1 hu'2 hen
          rw [← hP₂] at hen
          have hmid0 : ∀ s ∈ mid, 0 ≤ s := fun s hs => h0' s (by rw [hml]; simp [hs])
          have hl0 : ∀ s ∈ l, 0 ≤ s := fun s hs => h0' s (by rw [hml]; simp [hs])
          have hmids := List.sum_nonneg hmid0
          have hls : l.sum ≤ 1 := by
            have : h.sum = mid.sum + l.sum := by rw [hml]; simp
            linarith
          have hmθ : mi * mid.sum ≤ Y := by
            calc mi * mid.sum ≤ mi * θ := by gcongr; linarith
              _ = θ * mi := by ring
              _ ≤ Y := th mi hmi0 (by rw [hS]; linarith)
          have hsk : pay κ ms (m * t - r) h = pay κ ms (m * t - r - mi * mid.sum) l ∧
              κ ≤ m * t - r - mi * mid.sum := by
            cases ms with
            | nil => exfalso; cases h <;> simp [pay] at hp
            | cons a as =>
              rw [hml] at hp ⊢
              exact pay_skip hmi0 mid l hmid0 (by linarith)
                (by linarith [hmθ.trans hY4]) hp
          have hclose : |y' + η - u₀| ≤ ei / 8 := by
            refine exit_close (μ := μ) (R := R) (d := d) hκ hei hη0 hη2 hη3 hμ2 hk1 hk0 ?_ hu0 huR hd0
              hdη hu'1 hu'2 (by linarith) (hen.trans ?_)
            · have : (1 - N / (N + 2) : ℝ) = 2 / (N + 2) := by field_simp; ring
              rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              linarith only [hRμ, hμ0]
            · have h1 := hbase (u₀ - u') (by linarith)
              have h2 : P₂ * mid.sum ≤ P₂ * Δ := by gcongr
              linarith only [h1, h2, hθP2]
          obtain ⟨c3, c4⟩ := abs_le.1 hclose
          rw [hsk.1]
          refine ht.perf l hl0 hls (ht.suffix (t :: mid) l (by rw [List.cons_append, ← hml]; exact hQ.1))
            _ y' hsk.2 ?_ (by rw [← hsk.1]; exact hp)
          have hm5 := hmθ.trans hY5
          have hm6 := mul_nonneg hmi0 hmids
          rw [hu₀] at c3 c4
          rw [abs_le]
          constructor <;> linarith only [c3, c4, hm5, hm6, hr1, hr2, he1, hdη, hη3, hη0, hd0, he0, hei]
        · have : θ * 1 ≤ Y := th 1 zero_le_one hS1
          simp only [List.sum_nil]; linarith
        · refine ⟨hu00, huR, by linarith, by linarith, by simp, ?_, ?_, ?_⟩
          · rw [List.sum_nil, zero_add, zero_add]
            refine le_trans ?_ hslope
            have := hc.σ0; have := hc.A0
            gcongr
          · rw [List.sum_nil, zero_add]
            refine le_trans ?_ hc.hT
            unfold left
            have := hc.a0
            gcongr; exact min_le_right _ _
          · simp
      · exact absurd hp (lt_irrefl _)
  · -- tests
    refine ⟨fun h => v h + w h, v1.add w1, fun h a b => ?_, fun h a b hh => ⟨?_, ?_⟩⟩
    · have := v2 h a b; have := w2 h a b
      simp only [List.length_cons]; push_cast; linarith
    · have := w2 h a b; exact v3 h a b (by linarith)
    · have := v2 h a b; exact w3 h a b (by linarith)

theorem hasTimer {κ : ℝ} (hκ : 0 < κ) (ms : List ℝ) (hms : ∀ x ∈ ms, 0 < x) : HasTimer κ ms := by
  induction ms with
  | nil => exact hasTimer_nil κ
  | cons m ms ih =>
    exact hasTimer_cons hκ (hms m (by simp)) (fun x hx => hms x (List.mem_cons_of_mem _ hx))
      (ih fun x hx => hms x (List.mem_cons_of_mem _ hx))

theorem pay_le {κ B : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B) (h : List ℝ) : ∀ (ms : List ℝ) (r : ℝ),
    (∀ m ∈ ms, 0 < m ∧ m ≤ B) → 0 ≤ r → r ≤ max 1 B → (∀ t ∈ h, 0 ≤ t ∧ t ≤ 1) →
    pay κ ms r h ≤ B * max 1 B := by
  induction h with
  | nil =>
    intro ms r hm hr hr1 _
    cases ms with
    | nil => simp only [pay]; positivity
    | cons m ms => have := hm m (by simp); simp only [pay]; gcongr; exact this.2
  | cons t h ih =>
    intro ms r hm hr hr1 ht
    cases ms with
    | nil => simp only [pay]; positivity
    | cons m ms =>
      obtain ⟨a1, a2⟩ := hm m (by simp)
      obtain ⟨b1, b2⟩ := ht t (by simp)
      have hmt := mul_nonneg a1.le b1
      have ht' : ∀ s ∈ h, 0 ≤ s ∧ s ≤ 1 := fun s hs => ht s (by simp [hs])
      simp only [pay]
      split_ifs with c1 c2
      · exact ih _ _ hm (by linarith) (by linarith) ht'
      · refine ih _ _ (fun x hx => hm x (by simp [hx])) (by linarith) ?_ ht'
        have : m * t ≤ B * 1 := by gcongr
        exact le_trans (by linarith) (le_max_right _ _)
      · positivity

/-- **Realization.** -/
theorem realize : Realize := by
  intro κ m ms hκ hκ1 hm hms ε hε
  have hall : ∀ x ∈ m :: ms, 0 < x := by simpa using ⟨hm, hms⟩
  set B := (m :: ms).sum with hB
  have hBm : ∀ x ∈ m :: ms, 0 < x ∧ x ≤ B := fun x hx =>
    ⟨hall x hx, List.single_le_sum (fun y hy => (hall y hy).le) x hx⟩
  have hB0 : 0 ≤ B := List.sum_nonneg fun y hy => (hall y hy).le
  set lam := ε / (2 * (ms.length + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set Γ := B * max 1 B / lam with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  obtain ⟨e, ρ, he, hρ, h1⟩ := hasTimer hκ (m :: ms) hall Γ hΓ0 (ε / 2) (by positivity)
  obtain ⟨E, i1, i2, i3, G, g, L, M, Q, ht, ⟨w, w1, w2, w3⟩⟩ := h1 0 1 1 le_rfl one_pos one_pos
  have : FiniteDimensional ℝ (Pr ℝ E) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm
  have hG := Local.of_start ht.L0 ht.cvx ht.bdd (pr 1 0) (w := fun h => G (run g (pr 1 0) h) - G (pr 1 0))
    fun h _ _ => le_rfl
  refine (hG.add (w1.smul hlam0)).mono fun h a b => ?_
  have hstart : G (pr 1 0) ≤ m := by
    rw [ht.shapeF 1 zero_le_one]
    have := ramp_le hρ 1
    simp only [List.headD_cons]
    calc m * ramp ρ 1 ≤ m * 1 := by gcongr; simpa using this
      _ = m := mul_one m
  have hw := w2 h a b
  have hlen : lam * ((m :: ms).length : ℝ) = ε / 2 := by
    rw [hlam, List.length_cons]; push_cast; field_simp
  have hw' : -(ε / 2) ≤ lam * w h := by
    have := mul_le_mul_of_nonneg_left hw hlam0.le
    rw [mul_neg, hlen] at this; exact this
  have hnn := ht.nonneg (run g (pr 1 0) h)
  rcases le_or_gt (pay κ (m :: ms) 1 h) 0 with hp | hp
  · linarith
  rcases lt_or_ge (w h) Γ with hq | hq
  · have := safe_run le_rfl h _ _ (ht.perf h a b (w3 h a b hq) 1 1 hκ1 (by simpa using he.le) hp)
    linarith
  · have h2 := pay_le hκ.le hB0 h (m :: ms) 1 hBm zero_le_one (le_max_left _ _) fun t ht =>
      ⟨a t ht, (List.single_le_sum a t ht).trans b⟩
    have h3 : B * max 1 B ≤ lam * w h := by
      have := mul_le_mul_of_nonneg_left hq hlam0.le
      rwa [hΓ, mul_div_cancel₀ _ hlam0.ne'] at this
    linarith

/-- The ramp lemma from the timer law alone. -/
theorem ramp_of_timerLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : TimerLaw β) : RampLemma β :=
  ramp_of_timer hβ0 hβ1 realize ht

end Lower

#print axioms Lower.ramp_of_timerLaw
