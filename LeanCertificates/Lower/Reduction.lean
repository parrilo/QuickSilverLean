import LeanCertificates.Lower.Quad
import LeanCertificates.Lower.Runs

/-!
# From the local ramp lemma to unrestricted steps (LEAN.md item 2, Appendix C3)

`RampLemma β`: for each `ε` some smooth convex function in finite dimension with bounded gradient
stays within `ε` of the elapsed time along gradient descent from the origin, for every list of
nonnegative steps of `β`-cost at most one. It implies the lower bound with any exponent above `1/β`.
-/

open Finset GD Filter

namespace Lower

def RampLemma (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (LV M : ℝ),
    0 ≤ LV ∧ RampFn β ε LV M V g

/-! ### Mixing -/

theorem mix_single {ι : Type} [Fintype ι] (α : ι → ℝ) (hα : ∀ i, 0 < α i) (hs : ∑ i, α i ≤ 1)
    {v : ι → List ℝ → ℝ} (h : ∀ i, Attains (v i)) (h0 : ∀ i l, 0 ≤ v i l) :
    ∃ w, Attains w ∧ (∀ l, 0 ≤ w l) ∧ ∀ i l, α i * v i l ≤ w l :=
  ⟨_, Attains.mix α hα hs h, fun l => sum_nonneg fun i _ => mul_nonneg (hα i).le (h0 i l),
    fun i l => single_le_sum (f := fun i => α i * v i l)
      (fun j _ => mul_nonneg (hα j).le (h0 j l)) (mem_univ i)⟩

theorem attains_zero : Attains fun _ => 0 := by simpa using attains_quad (c := 0) le_rfl zero_le_one

theorem sum_uniform (n : ℕ) (hn : 0 < n) : ∑ _i : Fin n, (1 / n : ℝ) ≤ 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [this]

theorem sum_half (N : ℕ) : ∑ i : Fin N, (1 / 2 : ℝ) ^ (i.val + 1) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1))]
  have : ∀ n : ℕ, ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [this]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N]

/-- One function for all lists of choices of length `m` with entries at most `N`. -/
theorem mix_choices (m N : ℕ) {v : List (ℕ × ℕ) → List ℝ → ℝ}
    (h : ∀ cs, (∀ c ∈ cs, 1 ≤ c.1) → cs.length = m → Attains (v cs)) (h0 : ∀ cs l, 0 ≤ v cs l) :
    ∃ w, Attains w ∧ (∀ l, 0 ≤ w l) ∧ ∀ cs : List (ℕ × ℕ), cs.length = m →
      (∀ c ∈ cs, 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ c.1 ≤ N ∧ c.2 ≤ N) → ∀ l,
        (cs.map fun c => (1 / 2 : ℝ) ^ (c.1 + c.2)).prod * v cs l ≤ w l := by
  let α1 : Fin N × Fin N → ℝ := fun c => (1 / 2) ^ (c.1.val + 1) * (1 / 2) ^ (c.2.val + 1)
  let L : (Fin m → Fin N × Fin N) → List (ℕ × ℕ) := fun f =>
    List.ofFn fun i => ((f i).1.val + 1, (f i).2.val + 1)
  have hs1 : ∑ c, α1 c ≤ 1 := by
    simp only [α1, Fintype.sum_prod_type, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have := sum_half N
    have h2 : 0 ≤ ∑ i : Fin N, (1 / 2 : ℝ) ^ (i.val + 1) := sum_nonneg fun i _ => by positivity
    nlinarith
  obtain ⟨w, h1, h2, h3⟩ := mix_single (ι := Fin m → Fin N × Fin N) (fun f => ∏ i, α1 (f i))
    (fun f => prod_pos fun i _ => by positivity) (by
      rw [← Fintype.sum_pow]
      exact pow_le_one₀ (sum_nonneg fun c _ => by positivity) hs1)
    (v := fun f => v (L f)) (fun f => h _ (by
      intro c hc
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hc
      simp) (by simp [L])) fun f l => h0 _ l
  refine ⟨w, h1, h2, fun cs hcs hN l => ?_⟩
  subst hcs
  let f : Fin cs.length → Fin N × Fin N := fun i =>
    (⟨(cs.get i).1 - 1, by have := hN _ (cs.get_mem i); omega⟩,
     ⟨(cs.get i).2 - 1, by have := hN _ (cs.get_mem i); omega⟩)
  have e : L f = cs := by
    refine List.ext_get (by simp [L]) fun i h1 h2 => ?_
    have := hN _ (cs.get_mem ⟨i, h2⟩)
    simp only [L, f, List.get_eq_getElem] at this ⊢
    refine Prod.ext ?_ ?_ <;> simp <;> omega
  have := h3 f l
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  conv_lhs => rw [← e]
  simp only [L, List.map_ofFn, List.prod_ofFn, α1, Function.comp]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_add]

/-! ### All chains together -/

theorem weight_gain {a : ℕ} (cs : List (ℕ × ℕ)) (h : ∀ c ∈ cs, 1 ≤ c.1) :
    ((2 : ℝ) ^ a) ^ (2 * cs.length) * (1 / 2) ^ (5 * (cs.map fun c => c.1 + c.2).sum)
      ≤ (cs.map fun c => (1 / 2 : ℝ) ^ (c.1 + c.2)).prod * gain (2 ^ a) cs ^ 2 := by
  induction cs with
  | nil => simp [gain]
  | cons c cs ih =>
    have h1 := ih fun d hd => h d (by simp [hd])
    have hc : (1 : ℝ) ≤ c.1 := by exact_mod_cast h c (by simp)
    have h2 : (c.1 : ℝ) ^ 4 ≤ 2 ^ (4 * c.1) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by linarith) (by exact_mod_cast (Nat.lt_two_pow_self).le) 4
    have h3 : ((2 : ℝ) ^ a) ^ 2 * (1 / 2) ^ (5 * (c.1 + c.2))
        ≤ (1 / 2) ^ (c.1 + c.2) * (2 ^ a / (c.1 : ℝ) ^ 2) ^ 2 := by
      have e : (1 / 2 : ℝ) ^ (5 * (c.1 + c.2)) = (1 / 2) ^ (c.1 + c.2) * (1 / 2) ^ (4 * (c.1 + c.2)) := by
        rw [← pow_add]; congr 1; ring
      have h4 : (1 / 2 : ℝ) ^ (4 * (c.1 + c.2)) ≤ 1 / (c.1 : ℝ) ^ 4 := by
        calc (1 / 2 : ℝ) ^ (4 * (c.1 + c.2)) ≤ (1 / 2) ^ (4 * c.1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 ^ (4 * c.1) := by rw [div_pow, one_pow]
          _ ≤ _ := one_div_le_one_div_of_le (by positivity) h2
      have e2 : (2 ^ a / (c.1 : ℝ) ^ 2) ^ 2 = ((2 : ℝ) ^ a) ^ 2 * (1 / (c.1 : ℝ) ^ 4) := by
        rw [div_pow]; ring
      rw [e, e2]
      calc _ = (1 / 2 : ℝ) ^ (c.1 + c.2) * (((2 : ℝ) ^ a) ^ 2 * (1 / 2) ^ (4 * (c.1 + c.2))) := by ring
        _ ≤ _ := by gcongr
    have h5 := mul_le_mul h3 h1 (by positivity) (by positivity)
    simp only [gain, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons] at h5 ⊢
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · rw [mul_add 5, pow_add, mul_add 2, pow_add]; ring
    · ring

theorem chain_numbers (D m R a : ℕ) (hm : 1 ≤ m) (hR : R = 7 * m) (ha : a = 30 + 3 * D) :
    (2 : ℝ) ≤ (1 / 2) ^ R * ((1 / 2) ^ (R + 2) * (((1 / 2) ^ (R + 4)) ^ 3 * (((2 : ℝ) ^ a) ^ (2 * m)
        * (1 / 2) ^ (5 * (D * m))) / 16)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = R + (R + 2) + (R + 4) * 3 + 5 * (D * m) + 4 := ⟨_, rfl⟩
  have h1 : X + 1 ≤ a * (2 * m) := by
    have e : a * (2 * m) = 60 * m + 6 * (D * m) := by rw [ha]; ring
    rw [e, hX, hR]; generalize D * m = z; omega
  have e2 : (1 / 2 : ℝ) ^ R * ((1 / 2) ^ (R + 2) * (((1 / 2) ^ (R + 4)) ^ 3 * (((2 : ℝ) ^ a) ^ (2 * m)
      * (1 / 2) ^ (5 * (D * m))) / 16)) = 2 ^ (a * (2 * m)) * (1 / 2) ^ X := by
    rw [hX, ← pow_mul 2, ← pow_mul (1 / 2 : ℝ), pow_add _ _ 4, pow_add _ _ (5 * (D * m)),
      pow_add _ _ ((R + 4) * 3), pow_add _ R (R + 2)]
    generalize (2 : ℝ) ^ (a * (2 * m)) = u
    generalize (1 / 2 : ℝ) ^ ((R + 4) * 3) = u1
    generalize (1 / 2 : ℝ) ^ (5 * (D * m)) = u2
    ring
  rw [e2, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
  calc (2 : ℝ) * 2 ^ X = 2 ^ (X + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1

/-- What a single function pays on every schedule that follows choices of total size `≤ D m`. -/
theorem all_chains {β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hramp : RampLemma β) (D : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ m : ℕ, 1 ≤ m → ∃ w, Attains w ∧ (∀ l, 0 ≤ w l) ∧
      ∀ (k : ℕ) (cs : List (ℕ × ℕ)) (pre : List ℝ) (μ : ℝ) (rest : List ℝ), k < 7 * m →
        2 * (m * Q) ≤ 2 ^ k → (∀ t ∈ pre ++ μ :: rest, 0 ≤ t) → 2 ^ k ≤ μ → cs.length = m →
        (∀ c ∈ cs, 1 ≤ c.1 ∧ 1 ≤ c.2) → Match β (2 ^ k) cs rest →
        (cs.map fun c => c.1 + c.2).sum ≤ D * m → (pre ++ μ :: rest).sum ≤ 2 ^ (7 * m) →
        2 ≤ w (pre ++ μ :: rest) := by
  set a : ℕ := 30 + 3 * D with ha
  set A : ℝ := 2 ^ a with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨n, V, gV, LV, M, hLV, hV⟩ := hramp (1 / (32 * A ^ 2)) (by positivity)
  have hε : A ^ 2 * (1 / (32 * A ^ 2)) ≤ 1 / 32 := le_of_eq (by field_simp)
  set Q : ℝ := LV + 32 * (1 / 4 + A * M + A) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨Q, hQ0, fun m hm => ?_⟩
  set R := 7 * m with hR
  set r : ℝ := (1 / 2) ^ (R + 4) with hr
  have hr0 : 0 < r := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- one chain
  have one : ∀ (k j : ℕ) (cs : List (ℕ × ℕ)), ∃ w, ((∀ c ∈ cs, 1 ≤ c.1) → Attains w) ∧
      (∀ l, 0 ≤ w l) ∧ ((∀ c ∈ cs, 1 ≤ c.1) → cs.length = m → 2 * (m * Q) ≤ 2 ^ k →
        ∀ (pre : List ℝ) (μ : ℝ) (rest : List ℝ), (∀ t ∈ pre ++ μ :: rest, 0 ≤ t) → 2 ^ k ≤ μ →
          2 * (pre.sum / 2 ^ k) ≤ j → (j : ℝ) - 1 ≤ 2 * (pre.sum / 2 ^ k) → Match β (2 ^ k) cs rest →
          (pre ++ μ :: rest).sum ≤ 2 ^ R →
          r * (r * 2 ^ k * gain A cs) ^ 2 / 16 ≤ w (pre ++ μ :: rest)) := by
    intro k j cs
    by_cases hcs : ∀ c ∈ cs, 1 ≤ c.1
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hcs, fun _ => le_rfl, fun h => absurd h hcs⟩
    set H : ℝ := 2 ^ k with hH
    have hH0 : 0 < H := by positivity
    by_cases hsm : 16 * r + (r + cs.length * (Q / H)) ≤ 1
    swap
    · refine ⟨fun _ => 0, fun _ => attains_zero, fun _ => le_rfl, fun _ hl hQH => absurd ?_ hsm⟩
      have h1 : m * (Q / H) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hH0]; linarith
      have h2 : r ≤ (1 / 2) ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hl]; norm_num at h2; linarith
    obtain ⟨E, i1, i2, i3, W, gW, hW⟩ := chain hV hA0 hβ0 hβ1 hε hLV hH0 hr0 cs hcs
      (j * (r * H) / 2) (r * H) (by positivity)
    obtain ⟨w, w1, w2, w3⟩ := hW.open hr0 (by positivity) hsm (by positivity)
    refine ⟨w, fun _ => w1, w2, fun _ hl hQH pre μ rest h0 hμ hj1 hj2 hmat hsum => ?_⟩
    have hrs : r * (pre ++ μ :: rest).sum ≤ 1 / 16 := by
      calc r * (pre ++ μ :: rest).sum ≤ r * 2 ^ R := by gcongr
        _ = 1 / 16 := by rw [hr, pow_add, mul_right_comm, ← mul_pow]; norm_num
    have hp0 : 0 ≤ pre.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
    have hr1 : 0 ≤ rest.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
    rw [List.sum_append, List.sum_cons] at hrs
    have hμ0 : 0 ≤ μ := h0 μ (by simp)
    have e1 : 2 * (pre.sum / H) * H = 2 * pre.sum := by field_simp
    refine w3 pre μ rest h0 ?_ ?_ ?_ ⟨hmat, ?_⟩
    · have := mul_le_mul_of_nonneg_right hj1 hH0.le
      rw [e1] at this
      nlinarith
    · have := mul_le_mul_of_nonneg_right hj2 hH0.le
      rw [e1] at this
      nlinarith
    · nlinarith [mul_nonneg hr0.le hμ0, mul_nonneg hr0.le hr1]
    · nlinarith [mul_nonneg hr0.le hμ0, mul_nonneg hr0.le hp0]
  choose v v1 v2 v3 using one
  -- mix over choices, opening durations and scales
  set J := 2 ^ (R + 1) + 2 with hJ
  have m1 := fun k j => mix_choices m (D * m) (v := v k j) (fun cs h _ => v1 k j cs h) (v2 k j)
  choose u u1 u2 u3 using m1
  have hRpos : 0 < R := by omega
  have hJ0 : 0 < J := by positivity
  have m2 := fun k => mix_single (ι := Fin J) (fun _ => (1 / J : ℝ)) (fun _ => by positivity)
    (sum_uniform J hJ0) (fun j => u1 k j) (fun j => u2 k j)
  choose y y1 y2 y3 using m2
  obtain ⟨w, w1, w2, w3⟩ := mix_single (ι := Fin R) (fun _ => (1 / R : ℝ)) (fun _ => by positivity)
    (sum_uniform R hRpos) (fun k => y1 k) (fun k => y2 k)
  refine ⟨w, w1, w2, fun k cs pre μ rest hk hQH h0 hμ hl hcs hmat hsz hsum => ?_⟩
  set H : ℝ := 2 ^ k with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hp0 : 0 ≤ pre.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
  have hr1 : 0 ≤ rest.sum := List.sum_nonneg fun t ht => h0 t (by simp [ht])
  have hx0 : 0 ≤ 2 * (pre.sum / H) := by positivity
  set j := ⌊2 * (pre.sum / H)⌋₊ + 1 with hj
  have hj1 : 2 * (pre.sum / H) ≤ j := by rw [hj]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hj2 : (j : ℝ) - 1 ≤ 2 * (pre.sum / H) := by
    rw [hj]; push_cast; linarith [Nat.floor_le hx0]
  have hjJ : j < J := by
    have h1 : pre.sum / H ≤ 2 ^ R := by
      refine (div_le_self hp0 hH1).trans (le_trans ?_ hsum)
      rw [List.sum_append, List.sum_cons]
      linarith [h0 μ (by simp)]
    have h2 : (j : ℝ) < J := by
      rw [hJ]; push_cast; rw [pow_succ]; linarith
    exact_mod_cast h2
  have hN : ∀ c ∈ cs, 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ c.1 ≤ D * m ∧ c.2 ≤ D * m := by
    intro c hc
    have := List.single_le_sum (l := cs.map fun c => c.1 + c.2) (by simp) _ (List.mem_map_of_mem hc)
    have := hcs c hc
    omega
  have b1 := v3 k j cs (fun c hc => (hcs c hc).1) hl hQH pre μ rest h0 hμ hj1 hj2 hmat hsum
  have b2 := u3 k j cs hl hN (pre ++ μ :: rest)
  have b3 := y3 k ⟨j, hjJ⟩ (pre ++ μ :: rest)
  have b4 := w3 ⟨k, hk⟩ (pre ++ μ :: rest)
  dsimp only at b3 b4
  set lst := pre ++ μ :: rest
  set P := (cs.map fun c => (1 / 2 : ℝ) ^ (c.1 + c.2)).prod with hP
  have hP0 : 0 ≤ P := List.prod_nonneg fun x hx => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; positivity
  have c1 : 1 / (R : ℝ) * (1 / J * (P * (r * (r * H * gain A cs) ^ 2 / 16))) ≤ w lst := by
    refine le_trans ?_ b4
    gcongr
    refine le_trans ?_ b3
    gcongr
    exact (mul_le_mul_of_nonneg_left b1 hP0).trans b2
  refine le_trans ?_ c1
  have g1 := weight_gain (a := a) cs fun c hc => (hcs c hc).1
  rw [hl] at g1
  have g2 : (1 / 2 : ℝ) ^ (5 * (D * m)) ≤ (1 / 2) ^ (5 * (cs.map fun c => c.1 + c.2).sum) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have g3 : (A ^ (2 * m)) * (1 / 2) ^ (5 * (D * m)) ≤ P * gain A cs ^ 2 :=
    (mul_le_mul_of_nonneg_left g2 (by positivity)).trans g1
  have hRle : (R : ℝ) ≤ 2 ^ R := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hJle : (J : ℝ) ≤ 2 ^ (R + 2) := by
    have : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
    rw [hJ]; push_cast; rw [pow_succ, pow_add]; linarith
  have g4 : (1 / 2 : ℝ) ^ R ≤ 1 / R := by
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hRle
  have g5 : (1 / 2 : ℝ) ^ (R + 2) ≤ 1 / J := by
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hJle
  calc (2 : ℝ) ≤ (1 / 2) ^ R * ((1 / 2) ^ (R + 2) * (((1 / 2) ^ (R + 4)) ^ 3 * (A ^ (2 * m)
        * (1 / 2) ^ (5 * (D * m))) / 16)) := by
        rw [hA]; exact chain_numbers D m R a hm hR ha
    _ ≤ 1 / R * (1 / J * (r ^ 3 * (P * gain A cs ^ 2) / 16)) := by
        rw [← hr]; gcongr
    _ ≤ 1 / R * (1 / J * (P * (r * (r * H * gain A cs) ^ 2 / 16))) := by
        have : P * (r * (r * H * gain A cs) ^ 2 / 16)
            = H ^ 2 * (r ^ 3 * (P * gain A cs ^ 2) / 16) := by ring
        rw [this]
        gcongr
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH1)

/-! ### The quadratic tests -/

theorem quads (T : ℕ) {D : ℝ} (hD : 1 ≤ D) : Attains fun h => 1 / (4 * T + 3 : ℕ) *
    ∑ j ∈ range (4 * T + 3), 1 / (2 * D) * (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
      (h.map fun s => 1 - 1 / D * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2 := by
  set N := 4 * T + 3 with hN
  have h1 := Attains.mix (ι := Fin N) (fun _ => (1 / N : ℝ)) (fun _ => by positivity)
    (sum_uniform N (by omega)) (fun j => attains_quad
      (c := Real.sin (2 * Real.pi * (j.val / N)) ^ 2 / D) (by positivity) (by
        rw [div_le_one (by linarith)]; exact (Real.sin_sq_le_one _).trans hD))
  refine h1.mono fun h _ => le_of_eq ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 / (N : ℝ) * (Real.sin (2 * Real.pi * (j / N)) ^ 2 / D / 2
    * (h.map fun t => 1 - Real.sin (2 * Real.pi * (j / N)) ^ 2 / D * t).prod ^ 2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (h.map fun t => 1 - Real.sin (2 * Real.pi * (j / N)) ^ 2 / D * t)
      = h.map fun s => 1 - 1 / D * s * Real.sin (2 * Real.pi * (j / N)) ^ 2 :=
    List.map_congr_left fun t _ => by ring
  rw [this]; ring

theorem prod_ge {c : ℝ} (hc : 0 ≤ c) (l : List ℝ) (h : ∀ t ∈ l, 0 ≤ t) :
    1 + c * l.sum ≤ (l.map fun t => 1 + c * t).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := ih fun s hs => h s (by simp [hs])
    have h2 := mul_nonneg hc (h t (by simp))
    have h3 := mul_nonneg hc (List.sum_nonneg (l := l) fun s hs => h s (List.mem_cons_of_mem t hs))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + c * t)]

theorem prod_ge' {x : ℝ} (hx : 0 ≤ x) (l : List ℝ) (h : ∀ t ∈ l, 0 ≤ t) (hs : x * l.sum ≤ 1) :
    1 - x * l.sum ≤ (l.map fun t => 1 - x * t).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h2 := mul_nonneg hx (h t (by simp))
    have h3 := mul_nonneg hx (List.sum_nonneg (l := l) fun s hs => h s (List.mem_cons_of_mem t hs))
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hs ⊢
    have h1 := ih (fun s hs => h s (by simp [hs])) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by nlinarith : 0 ≤ 1 - x * t), mul_nonneg h2 h3]

theorem prod_split (x H : ℝ) (l : List ℝ) : (l.map fun t => 1 - x * t).prod
    = ((l.filter fun t => decide (H ≤ t)).map fun t => 1 - x * t).prod
      * ((l.map fun t => if t < H then t else 0).map fun t => 1 - x * t).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases ht : H ≤ t
    · simp only [List.map_cons, List.prod_cons, ih, List.filter_cons, ht, decide_true, ite_true,
        not_lt.2 ht, ite_false]; ring
    · simp only [List.map_cons, List.prod_cons, ih, List.filter_cons, ht, decide_false,
        not_le.1 ht, ite_true]; simp; ring

/-- Consequences of tiny quadratic values. `σ²` bounds the average of the squared polynomial. -/
theorem quad_consequences {T : ℕ} {D σ : ℝ} (hD : 0 < D) (hσ : 0 ≤ σ) (h : List ℝ) (hT : h.length = T)
    (h0 : ∀ t ∈ h, 0 ≤ t)
    (hq : ∑ j ∈ range (4 * T + 3), (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
      (h.map fun s => 1 - 1 / D * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2
        ≤ (4 * T + 3 : ℕ) * σ ^ 2) :
    h.sum ≤ D * (2 * T + 1) ^ 3 * ((4 * T + 3) * σ * 3) ∧
    ∀ (m : ℕ) (H : ℝ), cnt H h ≤ m → (h.map fun t => if t < H then t else 0).sum ≤ D / 2 →
      1 ≤ (2 * m + 1) * ((4 * m + 3) * (2 * σ) * 3) := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hc : 0 ≤ 1 / D := by positivity
  constructor
  · set t : ℝ := 1 / (2 * T + 1) with ht
    have ht0 : 0 < t := by positivity
    have h1 := steps_extrapolate (c := 1 / D) h (N := 4 * T + 3) (by omega) hσ ht0.le
      (by rw [hT, ht]; field_simp; rfl) hq
    rw [hT] at h1
    have h2 : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht0.le
    have h3 := prod_ge (c := 1 / D * Real.sinh t ^ 2) (by positivity) h h0
    have e : (h.map fun s => 1 + 1 / D * s * Real.sinh t ^ 2)
        = h.map fun s => 1 + 1 / D * Real.sinh t ^ 2 * s :=
      List.map_congr_left fun s _ => by ring
    rw [e] at h1
    have hs0 : 0 ≤ h.sum := List.sum_nonneg h0
    have h4 : t ^ 2 / D * h.sum ≤ 1 / D * Real.sinh t ^ 2 * h.sum := by
      have : t ^ 2 / D ≤ 1 / D * Real.sinh t ^ 2 := by
        rw [div_eq_inv_mul, one_div]; gcongr
      gcongr
    have h5 : t * (t ^ 2 / D * h.sum) ≤ (4 * T + 3) * σ * 3 := by
      calc t * (t ^ 2 / D * h.sum) ≤ Real.sinh t
            * |(h.map fun s => 1 + 1 / D * Real.sinh t ^ 2 * s).prod| := by
            refine mul_le_mul h2 (le_trans (by linarith) (le_abs_self _)) (by positivity)
              (ht0.le.trans h2)
        _ ≤ _ := h1
        _ ≤ _ := by gcongr
    have e2 : h.sum = D * (2 * T + 1) ^ 3 * (t * (t ^ 2 / D * h.sum)) := by
      rw [ht]; field_simp
    rw [e2]
    gcongr
  · intro m H hm hs
    set B := h.filter fun t => decide (H ≤ t) with hB
    have hBl : B.length ≤ m := hm
    have hBT : B.length ≤ T := hT ▸ List.length_filter_le _ _
    set t : ℝ := 1 / (2 * m + 1) with ht
    have ht0 : 0 < t := by positivity
    have hsq : ∑ j ∈ range (4 * T + 3), (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
      (B.map fun s => 1 - 1 / D * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2
        ≤ (4 * T + 3 : ℕ) * (2 * σ) ^ 2 := by
      have : ((4 * T + 3 : ℕ) : ℝ) * (2 * σ) ^ 2 = 4 * ((4 * T + 3 : ℕ) * σ ^ 2) := by ring
      rw [this]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      set s := Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) with hsdef
      have e : ∀ l : List ℝ, (l.map fun u => 1 - 1 / D * u * s ^ 2)
          = l.map fun u => 1 - s ^ 2 / D * u := fun l => List.map_congr_left fun u _ => by ring
      rw [e, e, prod_split (s ^ 2 / D) H h]
      have hx0 : 0 ≤ s ^ 2 / D := by positivity
      have hx1 : s ^ 2 / D * (D / 2) ≤ 1 / 2 := by
        have := Real.sin_sq_le_one (2 * Real.pi * (j / (4 * T + 3 : ℕ)))
        have e3 : s ^ 2 / D * (D / 2) = s ^ 2 / 2 := by field_simp
        rw [e3]; linarith
      have hx2 := (mul_le_mul_of_nonneg_left hs hx0).trans hx1
      have h6 := prod_ge' hx0 (h.map fun t => if t < H then t else 0) (by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        split_ifs
        · exact h0 u hu
        · exact le_rfl) (by linarith)
      set p := (B.map fun u => 1 - s ^ 2 / D * u).prod
      set r := ((h.map fun t => if t < H then t else 0).map fun t => 1 - s ^ 2 / D * t).prod
      have h7 : 1 / 2 ≤ r := by linarith
      have h8 : 1 ≤ 4 * r ^ 2 := by nlinarith
      calc (s * p) ^ 2 = (s * p) ^ 2 * 1 := by ring
        _ ≤ (s * p) ^ 2 * (4 * r ^ 2) := by gcongr
        _ = _ := by ring
    have hBm : (B.length : ℝ) ≤ m := by exact_mod_cast hBl
    have h1 := steps_extrapolate (c := 1 / D) B (N := 4 * T + 3) (by omega) (by positivity) ht0.le
      (by
        have : t * (2 * B.length + 1) ≤ t * (2 * m + 1) := by gcongr
        refine this.trans (le_of_eq ?_)
        rw [ht]; field_simp) hsq
    have h2 : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht0.le
    have h3 := prod_ge (c := 1 / D * Real.sinh t ^ 2) (by positivity) B
      (fun s hs => h0 s (List.mem_of_mem_filter hs))
    have h3' : 0 ≤ B.sum := List.sum_nonneg fun s hs => h0 s (List.mem_of_mem_filter hs)
    have e : (B.map fun s => 1 + 1 / D * s * Real.sinh t ^ 2)
        = B.map fun s => 1 + 1 / D * Real.sinh t ^ 2 * s :=
      List.map_congr_left fun s _ => by ring
    rw [e] at h1
    have h4 : (1 : ℝ) ≤ |(B.map fun s => 1 + 1 / D * Real.sinh t ^ 2 * s).prod| := by
      refine le_trans ?_ ((h3).trans (le_abs_self _))
      have : 0 ≤ 1 / D * Real.sinh t ^ 2 * B.sum := by positivity
      linarith
    have h5 : t ≤ (4 * m + 3) * (2 * σ) * 3 := by
      calc t ≤ Real.sinh t * 1 := by rw [mul_one]; exact h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (ht0.le.trans h2)
        _ ≤ _ := h1
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * m + 1)
    rwa [ht, mul_one_div_cancel (by positivity)] at this

/-! ### Asymptotics -/

noncomputable def lg (T : ℕ) : ℕ := Nat.log 2 T + 1

theorem lt_lg (T : ℕ) : T < 2 ^ lg T := Nat.lt_pow_succ_log_self (by norm_num) T

theorem ev_lg (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T : ℕ in atTop, c * (lg T : ℝ) ^ 2 ≤ (T : ℝ) ^ δ := by
  have h1 : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 h1
  have h3 : ∀ᶠ n : ℕ in atTop, |c| * (2 : ℝ) ^ δ * ((n : ℝ) ^ 2 / ((2 : ℝ) ^ δ) ^ n) ≤ 1 := by
    have := h2.const_mul (|c| * (2 : ℝ) ^ δ)
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  have h4 : Tendsto lg atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2 ^ n)] with T hT
    have := Nat.le_log_of_pow_le (by norm_num) hT
    simp only [lg]; omega
  filter_upwards [h4.eventually h3, eventually_ge_atTop 1] with T h5 hT
  have h6 : ((2 : ℝ) ^ δ) ^ lg T ≤ (2 : ℝ) ^ δ * (T : ℝ) ^ δ := by
    rw [lg, pow_succ, mul_comm]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    refine Real.rpow_le_rpow (by positivity) ?_ hδ.le
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hp : 0 < ((2 : ℝ) ^ δ) ^ lg T := by positivity
  rw [mul_div_assoc', div_le_one hp] at h5
  have h7 := h5.trans h6
  have h8 : 0 < (2 : ℝ) ^ δ := by linarith
  have h9 : |c| * (lg T : ℝ) ^ 2 ≤ (T : ℝ) ^ δ := by
    refine le_of_mul_le_mul_left ?_ h8
    linarith
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans h9

theorem ev_const (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T : ℕ in atTop, c ≤ (T : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

set_option maxHeartbeats 1000000 in
/-- **The reduction.** A ramp lemma at `β` gives hard instances for every exponent above `1/β`. -/
theorem hard_of_ramp {β q : ℝ} (hβ0 : 1 / 2 < β) (hβ1 : β < 1) (hramp : RampLemma β)
    (hq : 1 / β < q) : ∃ T₀ : ℕ, ∀ T ≥ T₀, HardInstance T ((T : ℝ) ^ (-q)) := by
  have hβ : 0 < β := by linarith
  have hβ2 : 1 / β < 2 := by rw [div_lt_iff₀ hβ]; linarith
  have hβ3 : 1 < 1 / β := by rw [lt_div_iff₀ hβ]; linarith
  -- parameters `1/β < 1/b < q' < p < min q 2`
  obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min hq hβ2)
  obtain ⟨b', hb1, hb2⟩ := exists_between hp1
  obtain ⟨q', hq1, hq2⟩ := exists_between hb2
  have hpq := hp2.trans_le (min_le_left _ _)
  have hp3 := hp2.trans_le (min_le_right _ _)
  set b := 1 / b' with hbdef
  have hb'0 : 1 < b' := by linarith
  have hb0 : 0 < b := by positivity
  have hb'1 : 1 / b = b' := by rw [hbdef, one_div_one_div]
  have hbβ : b < β := by rw [hbdef, one_div_lt (by linarith) hβ]; exact hb1
  have hbq : 1 < q' * b := by rw [hbdef, mul_one_div, one_lt_div (by linarith)]; exact hq1
  obtain ⟨C, hC, hscale⟩ := exists_scale (β := β) (q' := q') hb0 hbβ (by linarith)
  obtain ⟨D, hD⟩ := exists_nat_ge (12 * C + 5)
  obtain ⟨Q, hQ, hchains⟩ := all_chains hβ0.le hβ1.le hramp D
  set δ := (p - q') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have key : ∀ᶠ T : ℕ in atTop, HardInstance T ((T : ℝ) ^ (-q)) := by
    filter_upwards [eventually_ge_atTop 3500, ev_const 2 (by linarith : 0 < q' - 1),
      ev_const C (by linarith : 0 < q' * b - 1), ev_lg 400 hδ0,
      ev_lg (2 * Q * C) (by linarith : 0 < q' - b')] with T hT e1 e2 e4 e5
    have hTr : (3500 : ℝ) ≤ T := by exact_mod_cast hT
    have hT0 : (0 : ℝ) < T := by linarith
    have hT1 : (1 : ℝ) ≤ T := by linarith
    set m := lg T with hm
    have hm1 : 1 ≤ m := by rw [hm, lg]; omega
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    obtain ⟨w, w1, w2, w3⟩ := hchains m hm1
    have hTq1 : 1 ≤ (T : ℝ) ^ q' := Real.one_le_rpow hT1 (by linarith)
    have hq := quads T (D := 2 * (T : ℝ) ^ q') (by linarith)
    have hmix := Attains.mix (ι := Bool) (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num)
      (by simp) (v := fun i => Bool.rec w (fun h => 1 / (4 * T + 3 : ℕ) *
    ∑ j ∈ range (4 * T + 3), 1 / (2 * (2 * (T : ℝ) ^ q')) * (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
      (h.map fun s => 1 - 1 / (2 * (T : ℝ) ^ q') * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2) i)
      (fun i => by cases i; exacts [w1, hq])
    have hεp : (T : ℝ) ^ (-q) ≤ (T : ℝ) ^ (-p) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hεp1 : (T : ℝ) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
    refine hmix.hard fun h hlen h0 => ?_
    simp only [Fintype.sum_bool]
    set qv := 1 / ((4 * T + 3 : ℕ) : ℝ) *
      ∑ j ∈ range (4 * T + 3), 1 / (2 * (2 * (T : ℝ) ^ q')) * (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
      (h.map fun s => 1 - 1 / (2 * (T : ℝ) ^ q') * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2
      with hqv
    have hqv0 : 0 ≤ qv := by rw [hqv]; positivity
    by_cases hbig : 2 * (T : ℝ) ^ (-p) ≤ qv
    · have := w2 h; linarith
    push Not at hbig
    suffices 2 ≤ w h by linarith
    -- the average of the squared polynomial is tiny
    set σ : ℝ := 3 * (T : ℝ) ^ (-δ) with hσ
    have hσ0 : 0 ≤ σ := by positivity
    have hσsq : 8 * (T : ℝ) ^ q' * (T : ℝ) ^ (-p) ≤ σ ^ 2 := by
      have : σ ^ 2 = 9 * ((T : ℝ) ^ q' * (T : ℝ) ^ (-p)) := by
        rw [hσ, mul_pow, ← Real.rpow_add hT0, ← Real.rpow_natCast ((T : ℝ) ^ (-δ)),
          ← Real.rpow_mul hT0.le, hδ]
        norm_num
        ring_nf
      rw [this]
      have : 0 ≤ (T : ℝ) ^ q' * (T : ℝ) ^ (-p) := by positivity
      linarith
    have hNpos : (0 : ℝ) < (4 * T + 3 : ℕ) := by positivity
    have hqs : ∑ j ∈ range (4 * T + 3), (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
        (h.map fun s => 1 - 1 / (2 * (T : ℝ) ^ q') * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2
          ≤ (4 * T + 3 : ℕ) * σ ^ 2 := by
      rw [← Finset.mul_sum] at hqv
      set Sg := ∑ j ∈ range (4 * T + 3), (Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) *
        (h.map fun s => 1 - 1 / (2 * (T : ℝ) ^ q') * s * Real.sin (2 * Real.pi * (j / (4 * T + 3 : ℕ))) ^ 2).prod) ^ 2
      have e : Sg = (4 * T + 3 : ℕ) * (4 * (T : ℝ) ^ q' * qv) := by
        rw [hqv]; field_simp; ring
      rw [e]
      gcongr
      refine le_trans ?_ hσsq
      have := mul_le_mul_of_nonneg_left hbig.le (by positivity : 0 ≤ 4 * (T : ℝ) ^ q')
      linarith
    obtain ⟨c1, c2⟩ := quad_consequences (D := 2 * (T : ℝ) ^ q') (by positivity) hσ0 h hlen h0 hqs
    -- total stepsize
    have hσ3 : σ ≤ 3 := by
      have : (T : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
      rw [hσ]; linarith
    have hTq2 : (T : ℝ) ^ q' ≤ T ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : q' ≤ 2)
      simpa using this
    have hsum : h.sum < 2 ^ (7 * m) := by
      have h1 : h.sum ≤ 2 * T ^ 2 * (3 * T) ^ 3 * ((7 * T) * 3 * 3) := by
        refine c1.trans ?_
        gcongr <;> linarith
      have h2 : 2 * (T : ℝ) ^ 2 * (3 * T) ^ 3 * ((7 * T) * 3 * 3) = 3402 * T ^ 6 := by ring
      have h3 : 3402 * (T : ℝ) ^ 6 < T ^ 7 := by
        have : 0 < (T : ℝ) ^ 6 := by positivity
        nlinarith
      have h4 : (T : ℝ) ≤ 2 ^ m := by exact_mod_cast (lt_lg T).le
      calc h.sum < (T : ℝ) ^ 7 := by linarith
        _ ≤ (2 ^ m) ^ 7 := by gcongr
        _ = _ := by rw [← pow_mul, mul_comm]
    -- few large steps cannot carry everything
    have hrem : ∀ k, cnt (2 ^ k) h ≤ m →
        (T : ℝ) ^ q' < (h.map fun t => if t < 2 ^ k then t else 0).sum := by
      intro k hk
      by_contra hc; push Not at hc
      have h1 := c2 m _ hk (by linarith)
      have h2 : (2 * (m : ℝ) + 1) * ((4 * m + 3) * (2 * σ) * 3) ≤ 378 * m ^ 2 * (T : ℝ) ^ (-δ) := by
        calc (2 * (m : ℝ) + 1) * ((4 * m + 3) * (2 * σ) * 3)
            ≤ (3 * m) * ((7 * m) * (2 * σ) * 3) := by gcongr <;> linarith
          _ = _ := by rw [hσ]; ring
      have h3 : 400 * (m : ℝ) ^ 2 * (T : ℝ) ^ (-δ) ≤ 1 := by
        calc 400 * (m : ℝ) ^ 2 * (T : ℝ) ^ (-δ) ≤ (T : ℝ) ^ δ * (T : ℝ) ^ (-δ) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hT0]; simp
      have h4 : 0 < (m : ℝ) ^ 2 * (T : ℝ) ^ (-δ) := by positivity
      linarith
    have f1 : 2 * (T : ℝ) ≤ (T : ℝ) ^ q' := by
      have := mul_le_mul_of_nonneg_right e1 hT0.le
      rwa [← Real.rpow_add_one hT0.ne', sub_add_cancel] at this
    have f2 : C * T ≤ ((T : ℝ) ^ q') ^ b := by
      have := mul_le_mul_of_nonneg_right e2 hT0.le
      rwa [← Real.rpow_add_one hT0.ne', sub_add_cancel, Real.rpow_mul hT0.le] at this
    obtain ⟨k, hk, k1, k2, k3⟩ := hscale T m (7 * m) h hlen h0 (fun t ht =>
      (List.single_le_sum h0 t ht).trans_lt hsum) (by omega) f1 f2 hrem
    obtain ⟨cs, pre, μ, rest, rfl, r1, r2, r3, r4, r5⟩ := exists_run (β := β) (H := 2 ^ k)
      (by positivity) hβ1.le hC.le hm1 h h0 k1 k3
    refine w3 k cs pre μ rest hk ?_ h0 r1 r2 r3 r4 ?_ hsum.le
    · -- the scale is large
      rw [hb'1] at k2
      have h1 : (T : ℝ) ^ (q' - b') ≤ C * 2 ^ k := by
        rw [Real.rpow_sub hT0, div_le_iff₀ (by positivity)]; linarith
      have h2 : (2 * (m * Q)) * C ≤ 2 ^ k * C := by
        calc (2 * (m * Q)) * C = 2 * Q * C * m := by ring
          _ ≤ 2 * Q * C * m ^ 2 := by gcongr; nlinarith only [hmr]
          _ ≤ C * 2 ^ k := e5.trans h1
          _ = _ := by ring
      exact le_of_mul_le_mul_right h2 hC
    · have : (((cs.map fun c => c.1 + c.2).sum : ℕ) : ℝ) ≤ (D * m : ℕ) := by
        rw [Nat.cast_mul]; exact r5.trans (mul_le_mul_of_nonneg_right hD (by linarith))
      exact_mod_cast this
  exact eventually_atTop.1 key

end Lower

#print axioms Lower.hard_of_ramp
