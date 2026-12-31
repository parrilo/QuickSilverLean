import LeanCertificates.Lower.Local

/-!
# From a law of slope ratios to a finite list of ramp chains

`Qv ω δ n t h` is the payoff of a ramp of slope one at distance `t`, when each crossing multiplies
the slope by an independent ratio with the finite law `ω` (a list of weights and ratios) and at most
`n` crossings are allowed. Margins are measured in time.
-/

namespace Lower

noncomputable def Qv (ω : List (ℝ × ℝ)) (δ : ℝ) : ℕ → ℝ → List ℝ → ℝ
  | _, t, [] => t
  | n, t, s :: h =>
    if s + δ ≤ t then Qv ω δ n (t - s) h
    else if t + δ ≤ s then
      match n with
      | 0 => 0
      | n + 1 => (ω.map fun a => a.1 * (a.2 ^ 2 * Qv ω δ n ((s - t) / a.2) h)).sum
    else 0

/-- Positive weights of total mass one and positive ratios. -/
structure Law (ω : List (ℝ × ℝ)) : Prop where
  pos : ∀ a ∈ ω, 0 < a.1 ∧ 0 < a.2
  one : (ω.map fun a => a.1).sum = 1

theorem Qv_nonneg {ω : List (ℝ × ℝ)} (hω : Law ω) {δ : ℝ} (hδ : 0 ≤ δ) (h : List ℝ) :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → (∀ s ∈ h, 0 ≤ s) → 0 ≤ Qv ω δ n t h := by
  induction h with
  | nil => intro n t ht _; exact ht
  | cons s h ih =>
    intro n t ht hs
    have hs' : ∀ s ∈ h, 0 ≤ s := fun x hx => hs x (by simp [hx])
    unfold Qv
    split_ifs with h1 h2
    · exact ih n _ (by linarith) hs'
    · cases n with
      | zero => exact le_rfl
      | succ n =>
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        obtain ⟨a1, a2⟩ := hω.pos a ha
        have := ih n ((s - t) / a.2) (div_nonneg (by linarith) a2.le) hs'
        positivity
    · exact le_rfl

theorem sum_map_le {ι : Type*} (l : List ι) {f g : ι → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

/-- More allowed crossings pay more. -/
theorem Qv_mono {ω : List (ℝ × ℝ)} (hω : Law ω) {δ : ℝ} (hδ : 0 ≤ δ) (h : List ℝ) :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → (∀ s ∈ h, 0 ≤ s) → Qv ω δ n t h ≤ Qv ω δ (n + 1) t h := by
  induction h with
  | nil => intro n t _ _; exact le_rfl
  | cons s h ih =>
    intro n t ht hs
    have hs' : ∀ s ∈ h, 0 ≤ s := fun x hx => hs x (by simp [hx])
    cases n with
    | zero =>
      have h0 := Qv_nonneg hω hδ (s :: h) 1 t ht hs
      by_cases h1 : s + δ ≤ t
      · simp only [Qv, h1, ite_true]; exact ih 0 _ (by linarith) hs'
      · have : Qv ω δ 0 t (s :: h) = 0 := by simp [Qv, h1]
        rw [this]; exact h0
    | succ n =>
      simp only [Qv]
      split_ifs with h1 h2
      · exact ih _ _ (by linarith) hs'
      · refine sum_map_le _ fun a ha => ?_
        obtain ⟨a1, a2⟩ := hω.pos a ha
        have := ih n ((s - t) / a.2) (div_nonneg (by linarith) a2.le) hs'
        gcongr
      · exact le_rfl

/-- All slope lists after a first slope `m`, with their weights. -/
noncomputable def chains (ω : List (ℝ × ℝ)) : ℕ → ℝ → List (ℝ × List ℝ)
  | 0, _ => [(1, [])]
  | n + 1, m => ω.flatMap fun a => (chains ω n (m * a.2)).map fun c => (a.1 * c.1, (m * a.2) :: c.2)

theorem chains_pos {ω : List (ℝ × ℝ)} (hω : Law ω) (n : ℕ) : ∀ m, 0 < m → ∀ c ∈ chains ω n m,
    0 < c.1 ∧ ∀ x ∈ c.2, 0 < x := by
  induction n with
  | zero => intro m _ c hc; simp [chains] at hc; subst hc; simp
  | succ n ih =>
    intro m hm c hc
    simp only [chains, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨a, ha, c, hc, rfl⟩ := hc
    obtain ⟨a1, a2⟩ := hω.pos a ha
    obtain ⟨b1, b2⟩ := ih (m * a.2) (by positivity) c hc
    refine ⟨mul_pos a1 b1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · positivity
    · exact b2 x hx

theorem sum_map_sub' {ι : Type*} (l : List ι) (f g : ι → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_flatMap {ι κ : Type*} (l : List ι) (f : ι → List κ) (g : κ → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem chains_one {ω : List (ℝ × ℝ)} (hω : Law ω) (n : ℕ) :
    ∀ m, ((chains ω n m).map fun c => c.1).sum = 1 := by
  induction n with
  | zero => intro m; simp [chains]
  | succ n ih =>
    intro m
    rw [chains, sum_flatMap, ← hω.one]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [List.map_map]
    have : ((fun c : ℝ × List ℝ => c.1) ∘ fun c : ℝ × List ℝ => (a.1 * c.1, (m * a.2) :: c.2))
        = fun c => a.1 * c.1 := rfl
    rw [this, List.sum_map_mul_left, ih, mul_one]

theorem pay_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (h : List ℝ) : ∀ (ms : List ℝ) (r : ℝ),
    (∀ m ∈ ms, 0 < m) → 0 ≤ r → 0 ≤ pay κ ms r h := by
  induction h with
  | nil =>
    intro ms r hm hr
    cases ms with
    | nil => exact le_rfl
    | cons m ms => exact mul_nonneg (hm m (by simp)).le hr
  | cons t h ih =>
    intro ms r hm hr
    cases ms with
    | nil => exact le_rfl
    | cons m ms =>
      simp only [pay]
      split_ifs with h1 h2
      · exact ih _ _ hm (by linarith)
      · exact ih _ _ (fun x hx => hm x (by simp [hx])) (by linarith)
      · exact le_rfl

/-- The average payoff of the chains is at least the value of the ratio recursion. -/
theorem Qv_le_pay {ω : List (ℝ × ℝ)} (hω : Law ω) {δ κ : ℝ} (hκ : 0 ≤ κ) (h : List ℝ) :
    ∀ (n : ℕ) (m r : ℝ), 0 < m → 0 ≤ r → κ ≤ m * δ →
      (∀ c ∈ chains ω n m, ∀ x ∈ c.2, κ ≤ x * δ) →
      m ^ 2 * Qv ω δ n (r / m) h
        ≤ ((chains ω n m).map fun c => c.1 * pay κ (m :: c.2) r h).sum := by
  induction h with
  | nil =>
    intro n m r hm hr _ _
    simp only [Qv, pay]
    rw [List.sum_map_mul_right, chains_one hω, one_mul]
    apply le_of_eq; field_simp
  | cons s h ih =>
    intro n m r hm hr hκm hc
    have hnn : 0 ≤ ((chains ω n m).map fun c => c.1 * pay κ (m :: c.2) r (s :: h)).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b1, b2⟩ := chains_pos hω n m hm c hc
      exact mul_nonneg b1.le (pay_nonneg hκ _ _ _ (by simpa using ⟨hm, b2⟩) hr)
    by_cases h1 : s + δ ≤ r / m
    · have h1' : m * s + κ ≤ r := by
        rw [le_div_iff₀ hm] at h1; linarith
      have e : r / m - s = (r - m * s) / m := by field_simp
      simp only [Qv, pay, h1, h1', ite_true, e]
      have hs : 0 ≤ r - m * s := by linarith
      exact ih n m _ hm hs hκm hc
    by_cases h2 : r / m + δ ≤ s
    · have h2' : r + κ ≤ m * s := by
        rw [← le_sub_iff_add_le, div_le_iff₀ hm] at h2; linarith
      cases n with
      | zero => simpa [Qv, h1, h2] using hnn
      | succ n =>
        have h3 : ¬ m * s + κ ≤ r ∨ κ = 0 := by
          by_cases h4 : m * s + κ ≤ r
          · right; linarith
          · left; exact h4
        by_cases h4 : m * s + κ ≤ r
        · -- degenerate case `κ = 0`, `m s = r`
          exfalso
          have h5 : κ = 0 := by rcases h3 with h3 | h3; exacts [absurd h4 h3, h3]
          have h6 : r = m * s := by linarith
          have h7 : r / m = s := by rw [h6]; field_simp
          rw [h7] at h1 h2
          exact h1 h2
        simp only [Qv, h1, h2, ite_false, ite_true]
        rw [chains, sum_flatMap, ← List.sum_map_mul_left]
        refine sum_map_le _ fun a ha => ?_
        obtain ⟨a1, a2⟩ := hω.pos a ha
        have hma : 0 < m * a.2 := by positivity
        have hsub : ∀ c ∈ chains ω n (m * a.2), ((a.1 * c.1, (m * a.2) :: c.2) : ℝ × List ℝ)
            ∈ chains ω (n + 1) m := fun c hc => by
          simp only [chains, List.mem_flatMap, List.mem_map]
          exact ⟨a, ha, c, hc, rfl⟩
        have hne : ∃ c, c ∈ chains ω n (m * a.2) := by
          by_contra hno
          push Not at hno
          have := chains_one hω n (m * a.2)
          rw [List.eq_nil_iff_forall_not_mem.2 hno] at this
          simp at this
        obtain ⟨c₀, hc₀⟩ := hne
        have := ih n (m * a.2) (m * s - r) hma (by linarith)
          (hc _ (hsub c₀ hc₀) _ (by simp)) (fun c hc' x hx => hc _ (hsub c hc') x (by simp [hx]))
        rw [List.map_map]
        have e : (s - r / m) / a.2 = (m * s - r) / (m * a.2) := by field_simp
        rw [e]
        calc m ^ 2 * (a.1 * (a.2 ^ 2 * Qv ω δ n ((m * s - r) / (m * a.2)) h))
            = a.1 * ((m * a.2) ^ 2 * Qv ω δ n ((m * s - r) / (m * a.2)) h) := by ring
          _ ≤ a.1 * ((chains ω n (m * a.2)).map
                fun c => c.1 * pay κ ((m * a.2) :: c.2) (m * s - r) h).sum := by gcongr
          _ = _ := by
            rw [← List.sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp, pay, h4, h2', ite_false, ite_true]; ring
    · have : Qv ω δ n (r / m) (s :: h) = 0 := by simp only [Qv, h1, h2, ite_false]
      rw [this, mul_zero]; exact hnn

/-- A finite list of positive numbers has a positive lower bound. -/
theorem exists_low (l : List ℝ) (h : ∀ x ∈ l, 0 < x) : ∃ c > 0, ∀ x ∈ l, c ≤ x := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a l ih =>
    obtain ⟨c, hc, h1⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨min a c, lt_min (h a (by simp)) hc, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h1 x hx)

/-- **Reduction of the timer law** to a law of ratios `ω` and weighted starting times `us`. -/
theorem timerLaw_of_ratio {β : ℝ} (H : ∀ ε > 0, ∃ (ω us : List (ℝ × ℝ)) (δ : ℝ) (n : ℕ), Law ω ∧
      0 < δ ∧ (∀ u ∈ us, 0 < u.1 ∧ 0 < u.2) ∧
      ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → (h.map fun t => t ^ β).sum ≤ 1 →
        h.sum - ε ≤ (us.map fun u => u.1 * (Qv ω δ n u.2 h - u.2)).sum) : TimerLaw β := by
  intro ε hε
  obtain ⟨ω, us, δ, n, hω, hδ, hus, H⟩ := H ε hε
  let cs : List (ℝ × ℝ × List ℝ) := us.flatMap fun u =>
    (chains ω n (1 / u.2)).map fun c => (u.1 * u.2 ^ 2 * c.1, 1 / u.2, c.2)
  have hcs : ∀ c ∈ cs, 0 < c.1 ∧ 0 < c.2.1 ∧ ∀ m ∈ c.2.2, 0 < m := by
    intro c hc
    simp only [cs, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨u, hu, c, hc, rfl⟩ := hc
    obtain ⟨u1, u2⟩ := hus u hu
    obtain ⟨c1, c2⟩ := chains_pos hω n (1 / u.2) (by positivity) c hc
    exact ⟨by positivity, by positivity, c2⟩
  obtain ⟨b, hb, hbl⟩ := exists_low (cs.flatMap fun c => c.2.1 :: c.2.2) (by
    intro x hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨-, h2, h3⟩ := hcs c hc
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h2, h3 x hx])
  refine ⟨cs, min 1 (b * δ), by positivity, min_le_left _ _, hcs, fun h h0 h1 => ?_⟩
  refine (H h h0 h1).trans ?_
  simp only [cs]
  rw [sum_flatMap]
  refine sum_map_le _ fun u hu => ?_
  obtain ⟨u1, u2⟩ := hus u hu
  have hu2 : 0 < 1 / u.2 := by positivity
  have hmem : ∀ c ∈ chains ω n (1 / u.2), ((u.1 * u.2 ^ 2 * c.1, 1 / u.2, c.2) : ℝ × ℝ × List ℝ) ∈ cs :=
    fun c hc => by
      simp only [cs, List.mem_flatMap, List.mem_map]; exact ⟨u, hu, c, hc, rfl⟩
  have hlow : ∀ c ∈ chains ω n (1 / u.2), ∀ x ∈ (1 / u.2) :: c.2, min 1 (b * δ) ≤ x * δ :=
    fun c hc x hx => (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (hbl x (List.mem_flatMap.2 ⟨_, hmem c hc, hx⟩)) hδ.le)
  obtain ⟨c₀, hc₀⟩ : ∃ c, c ∈ chains ω n (1 / u.2) := by
    by_contra hno
    push Not at hno
    have := chains_one hω n (1 / u.2)
    rw [List.eq_nil_iff_forall_not_mem.2 hno] at this
    simp at this
  have h2 := Qv_le_pay hω (by positivity : 0 ≤ min 1 (b * δ)) h n (1 / u.2) 1 hu2 zero_le_one
    (hlow c₀ hc₀ _ (by simp)) (fun c hc x hx => hlow c hc x (by simp [hx]))
  rw [one_div_one_div] at h2
  have e : (((chains ω n (1 / u.2)).map fun c => ((u.1 * u.2 ^ 2 * c.1, 1 / u.2, c.2) :
      ℝ × ℝ × List ℝ)).map fun c => c.1 * (pay (min 1 (b * δ)) (c.2.1 :: c.2.2) 1 h - c.2.1)).sum
      = u.1 * u.2 ^ 2 * (((chains ω n (1 / u.2)).map
          fun c => c.1 * pay (min 1 (b * δ)) (1 / u.2 :: c.2) 1 h).sum - 1 / u.2) := by
    have h3 := chains_one hω n (1 / u.2)
    rw [List.map_map, mul_sub, ← List.sum_map_mul_left]
    have : u.1 * u.2 ^ 2 * (1 / u.2)
        = ((chains ω n (1 / u.2)).map fun c => u.1 * u.2 ^ 2 * (1 / u.2) * c.1).sum := by
      rw [List.sum_map_mul_left, h3, mul_one]
    rw [this, ← sum_map_sub']
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp]; ring
  rw [e]
  calc u.1 * (Qv ω δ n u.2 h - u.2)
      = u.1 * u.2 ^ 2 * ((1 / u.2) ^ 2 * Qv ω δ n u.2 h - 1 / u.2) := by field_simp
    _ ≤ _ := by gcongr

end Lower

#print axioms Lower.timerLaw_of_ratio
