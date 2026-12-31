import LeanCertificates.Lower.TabNum

/-! # The table checker: soundness of one row and one cell -/

open Finset

namespace Lower.Fix

local notation "p₀" => (66783 / 100000 : ℝ)

theorem lH1 (x : ℝ) : HasDerivAt (fun x => Real.log (Hq x)) ((x - 1) / Hq x) x :=
  (Hq_deriv x).log (Hq_pos x).ne'

theorem lH2 (x : ℝ) : HasDerivAt (fun x => (x - 1) / Hq x) (1 / Hq x - ((x - 1) / Hq x) ^ 2) x := by
  have := ((hasDerivAt_id x).sub_const 1).div (Hq_deriv x) (Hq_pos x).ne'
  refine this.congr_deriv ?_
  have := (Hq_pos x).ne'
  simp only [id]; field_simp

theorem lH2_bounds (x : ℝ) : -(1 / 4) ≤ 1 / Hq x - ((x - 1) / Hq x) ^ 2 ∧
    1 / Hq x - ((x - 1) / Hq x) ^ 2 ≤ 2 := by
  have hH := Hq_pos x
  have e : 1 / Hq x - ((x - 1) / Hq x) ^ 2 = (Hq x - (x - 1) ^ 2) / Hq x ^ 2 := by field_simp
  have h1 : (x - 1) ^ 2 = 2 * Hq x - 1 := by unfold Hq; ring
  have h2 : 1 / 2 ≤ Hq x := by nlinarith [sq_nonneg (x - 1)]
  rw [e, h1]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (Hq x - 2)]
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem comp_div {f : ℝ → ℝ} {f' : ℝ} (c x : ℝ) (h : HasDerivAt f f' (x / c)) :
    HasDerivAt (fun x => f (x / c)) (f' * (1 / c)) x := by
  have k : HasDerivAt (fun x : ℝ => x / c) (1 / c) x := by simpa using (hasDerivAt_id x).div_const c
  exact HasDerivAt.comp x h k

theorem lH1c (c x : ℝ) : HasDerivAt (fun x => Real.log (Hq (x / c))) ((x / c - 1) / Hq (x / c) * (1 / c)) x :=
  comp_div (f := fun x => Real.log (Hq x)) c x (lH1 (x / c))

theorem lH2c (c x : ℝ) : HasDerivAt (fun x => (x / c - 1) / Hq (x / c) * (1 / c))
    ((1 / Hq (x / c) - ((x / c - 1) / Hq (x / c)) ^ 2) * (1 / c) * (1 / c)) x :=
  (comp_div (f := fun x => (x - 1) / Hq x) c x (lH2 (x / c))).mul_const (1 / c)

theorem concave_aux (a b c d : ℝ) : ∀ x : ℝ,
    HasDerivAt (fun x => Real.log (Hq x) - a * Real.log (Hq (x / c)) + b * Real.log (Hq (x / d)) - 3 / 2 * x ^ 2)
      ((x - 1) / Hq x - a * ((x / c - 1) / Hq (x / c) * (1 / c)) + b * ((x / d - 1) / Hq (x / d) * (1 / d))
        - 3 * x) x ∧
    HasDerivAt (fun x => (x - 1) / Hq x - a * ((x / c - 1) / Hq (x / c) * (1 / c))
        + b * ((x / d - 1) / Hq (x / d) * (1 / d)) - 3 * x)
      ((1 / Hq x - ((x - 1) / Hq x) ^ 2)
        - a * ((1 / Hq (x / c) - ((x / c - 1) / Hq (x / c)) ^ 2) * (1 / c) * (1 / c))
        + b * ((1 / Hq (x / d) - ((x / d - 1) / Hq (x / d)) ^ 2) * (1 / d) * (1 / d)) - 3) x := by
  intro x
  constructor
  · have h : HasDerivAt (fun x : ℝ => 3 / 2 * x ^ 2) (3 * x) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (3 / 2)).congr_deriv ?_
      norm_num; ring
    exact (((lH1 x).sub ((lH1c c x).const_mul a)).add ((lH1c d x).const_mul b)).sub h
  · have h : HasDerivAt (fun x : ℝ => 3 * x) 3 x := by simpa using (hasDerivAt_id' x).const_mul 3
    exact (((lH2 x).sub ((lH2c c x).const_mul a)).add ((lH2c d x).const_mul b)).sub h

theorem Dr_concave : ConcaveOn ℝ Set.univ (fun x => Dr x - 3 / 2 * x ^ 2) := by
  have h := concave_aux (27 / 10) (17 / 10) (17 / 10) ((17 / 10) ^ 2)
  refine concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
    (fun x _ => (h x).1.continuousAt.continuousWithinAt)
    (fun x _ => (h x).1.hasDerivWithinAt) (fun x _ => (h x).2.hasDerivWithinAt) (fun x _ => ?_)
  have a := lH2_bounds x
  have b := lH2_bounds (x / (17 / 10))
  have c := lH2_bounds (x / (17 / 10) ^ 2)
  generalize 1 / Hq x - ((x - 1) / Hq x) ^ 2 = A at *
  generalize 1 / Hq (x / (17 / 10)) - ((x / (17 / 10) - 1) / Hq (x / (17 / 10))) ^ 2 = B at *
  generalize 1 / Hq (x / (17 / 10) ^ 2) - ((x / (17 / 10) ^ 2 - 1) / Hq (x / (17 / 10) ^ 2)) ^ 2 = C at *
  norm_num at a b c ⊢
  linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem Dr_lower {x0 x1 x m : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (m0 : m ≤ Dr x0) (m1 : m ≤ Dr x1) :
    m - 3 / 8 * (x1 - x0) ^ 2 ≤ Dr x := by
  rcases (h0.trans h1).eq_or_lt with e | hlt
  · have : x = x0 := le_antisymm (e ▸ h1) h0
    subst this; nlinarith [sq_nonneg (x1 - x)]
  · have hd : 0 < x1 - x0 := by linarith
    set l := (x - x0) / (x1 - x0) with hl
    have l0 : 0 ≤ l := div_nonneg (by linarith) hd.le
    have l1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith
    have hx : x = (1 - l) * x0 + l * x1 := by
      have : l * (x1 - x0) = x - x0 := by rw [hl]; field_simp
      linarith
    have := Dr_concave.2 (Set.mem_univ x0) (Set.mem_univ x1) (show 0 ≤ 1 - l by linarith) l0 (by ring)
    simp only [smul_eq_mul] at this
    rw [← hx] at this
    have e : (1 - l) * x0 ^ 2 + l * x1 ^ 2 - x ^ 2 = l * (1 - l) * (x1 - x0) ^ 2 := by rw [hx]; ring
    have q : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
    have q2 := mul_le_mul_of_nonneg_right q (sq_nonneg (x1 - x0))
    have a0 := mul_le_mul_of_nonneg_left m0 (show 0 ≤ 1 - l by linarith)
    have a1 := mul_le_mul_of_nonneg_left m1 l0
    nlinarith

/-! ### Grid points -/

/-- `y s^i`, `y = (10240 + 7 e)/10240`. -/
noncomputable def xr (e : ℕ) (i : ℤ) : ℝ := (10240 + 7 * e) / 10240 * (17 / 10 : ℝ) ^ i

theorem xr_pos (e : ℕ) (i : ℤ) : 0 < xr e i := by unfold xr; positivity

theorem kn_pos (e : ℕ) (i : ℤ) : 0 < (kn e i).1 ∧ 0 < (kn e i).2 := by unfold kn; constructor <;> positivity

theorem kn_eq (e : ℕ) (i : ℤ) : ((kn e i).1 : ℝ) / (kn e i).2 = xr e i := by
  unfold kn xr
  rcases le_total 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : (-(n : ℤ)).toNat = 0 := by omega
    simp only [Int.toNat_natCast, this, zpow_natCast]
    push_cast; rw [div_pow]; field_simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have h1 : (-i).toNat = n := by omega
    have h2 : i.toNat = 0 := by omega
    have h3 : i = -(n : ℤ) := by omega
    rw [h1, h2, h3, zpow_neg, zpow_natCast]
    push_cast; rw [div_pow]; field_simp

theorem xr_div (e : ℕ) (i : ℤ) : xr e i / (17 / 10) = xr e (i - 1) := by
  unfold xr; rw [zpow_sub_one₀ (by norm_num)]; field_simp

theorem lh_sound (e : ℕ) (i : ℤ) : (lhL tab e i : ℝ) ≤ Real.log (Hq (xr e i)) * S ∧
    Real.log (Hq (xr e i)) * S ≤ lhU tab e i := by
  obtain ⟨h1, h2⟩ := kn_pos e i
  have e1 : (((kn e i).2 ^ 2 + (((kn e i).2 : ℤ) - (kn e i).1).natAbs ^ 2 : ℕ) : ℝ) / ((2 * (kn e i).2 ^ 2 : ℕ) : ℝ)
      = Hq (xr e i) := by
    have hm' : (0 : ℝ) < (kn e i).2 := by exact_mod_cast h2
    have : ((((kn e i).2 : ℤ) - (kn e i).1).natAbs : ℝ) ^ 2 = (((kn e i).2 : ℝ) - (kn e i).1) ^ 2 := by
      rw [Nat.cast_natAbs]; push_cast; exact sq_abs _
    rw [← kn_eq]; unfold Hq; push_cast; rw [this]; field_simp; ring
  constructor
  · have := logL_sound (n := (kn e i).2 ^ 2 + (((kn e i).2 : ℤ) - (kn e i).1).natAbs ^ 2) (m := 2 * (kn e i).2 ^ 2)
      (by positivity) (by positivity)
    rw [e1] at this; exact this
  · have := logU_sound (n := (kn e i).2 ^ 2 + (((kn e i).2 : ℤ) - (kn e i).1).natAbs ^ 2) (m := 2 * (kn e i).2 ^ 2)
      (by positivity) (by positivity)
    rw [e1] at this; exact this

theorem dL_sound (e : ℕ) (i : ℤ) : (dL tab e i : ℝ) ≤ Dr (xr e i) * S := by
  have h0 := (lh_sound e i).1
  have h1 := (lh_sound e (i - 1)).2
  have h2 := (lh_sound e (i - 2)).1
  unfold dL
  refine (fd_le _ (by norm_num)).trans ?_
  unfold Dr
  rw [show xr e i / (17 / 10) ^ 2 = xr e (i - 2) by
    rw [pow_two, ← div_div, xr_div, xr_div]; congr 1; ring, xr_div]
  push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem ul_lower {k0 k1 : Knot} (h0 : k0.Sound) (h1 : k1.Sound) {x : ℝ} (a : k0.x ≤ x) (b : x ≤ k1.x) :
    ((-ufU k0 k1 (-7208, 8192) nlev : ℤ) : ℝ) ≤ ul x * S := by
  have h := ufU_sound h0 h1 a b (A := (-7208, 8192)) (co := nlev) (by norm_num) (by simp [nlev, lev])
  have e : uf nlev.length (lvR (-7208, 8192) nlev) (((-7208 : ℤ) : ℝ) / ((8192 : ℕ) : ℝ)) x = -ul x := by
    have hlen : nlev.length = 16 := rfl
    unfold ul uf
    rw [hlen, neg_add, ← sum_neg_distrib]
    congr 1
    · norm_num [lbase]
    · refine sum_congr rfl fun j hj => ?_
      have : lvR (-7208, 8192) nlev j - ((-7208 : ℤ) : ℝ) / ((8192 : ℕ) : ℝ) = -(lvl j - lbase) := by
        unfold lvR lvl
        have hj' := mem_range.1 hj
        interval_cases j <;> norm_num [nlev, lev, lbase]
      rw [this]; ring
  simp only [] at h
  rw [e] at h
  push_cast; linarith

/-- The data of one row are correct. -/
structure RowOK (D : Dat) (R : Row) (x : ℝ) : Prop where
  D' : (R.D : ℝ) ≤ Dr x * S
  Q0 : 0 < R.Q
  Q' : (R.Q : ℝ) ≤ (1 - rq x) * S
  u0 : 0 < R.u
  u' : (R.u : ℝ) ≤ ul x * S
  V0 : 0 < R.V
  V' : (R.V : ℝ) ≤ (D.fr : ℝ) / 1000 * rq x * S
  w0 : x ^ (-p₀) ≤ (R.w0 : ℝ) / S
  w1 : (R.w1 : ℝ) / S ≤ x ^ (-p₀)

theorem mkRow_sound {D : Dat} {e : ℕ} {i : ℤ} (h : (mkRow tab D e i).good = true) {x : ℝ}
    (a : xr e i ≤ x) (b : x ≤ xr (e + 1) i) : RowOK D (mkRow tab D e i) x := by
  have hS := S_pos
  have hS40 : (S : ℝ) = 2 ^ 40 := by norm_num [S]
  simp only [mkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩ := h
  have s0 := Knot.ok_sound g0
  have s1 := Knot.ok_sound g1
  have x0 : (Knot.make (kn e i).1 (kn e i).2).x = xr e i := kn_eq e i
  have x1 : (Knot.make (kn (e + 1) i).1 (kn (e + 1) i).2).x = xr (e + 1) i := kn_eq (e + 1) i
  set k0 := Knot.make (kn e i).1 (kn e i).2
  set k1 := Knot.make (kn (e + 1) i).1 (kn (e + 1) i).2
  have a' : k0.x ≤ x := by rw [x0]; exact a
  have b' : x ≤ k1.x := by rw [x1]; exact b
  have hx0 := xr_pos e i
  have hx : 0 < x := hx0.trans_le a
  refine ⟨?_, g2, ?_, g3, ul_lower s0 s1 a' b', g4, ?_, ?_, ?_⟩
  · -- the second difference
    set dx := cd (S * ((kn (e + 1) i).1 * (kn e i).2 - (kn e i).1 * (kn (e + 1) i).2)) ((kn e i).2 * (kn (e + 1) i).2) with hdx
    obtain ⟨p1, p2⟩ := kn_pos e i
    obtain ⟨p3, p4⟩ := kn_pos (e + 1) i
    have hdx' : (xr (e + 1) i - xr e i) * S ≤ dx := by
      refine le_trans (le_of_eq ?_) (le_cd _ (by positivity))
      rw [← kn_eq, ← kn_eq]
      have : (0 : ℝ) < (kn e i).2 := by exact_mod_cast p2
      have : (0 : ℝ) < (kn (e + 1) i).2 := by exact_mod_cast p4
      push_cast; field_simp
    have hsq : 3 / 8 * (xr (e + 1) i - xr e i) ^ 2 * S ≤ cd (3 * dx * dx) (8 * S) := by
      refine le_trans ?_ (le_cd _ (by norm_num [S]))
      have h0 : 0 ≤ (xr (e + 1) i - xr e i) * S := mul_nonneg (by linarith) hS.le
      have := mul_self_le_mul_self h0 hdx'
      push_cast
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have m0 := dL_sound e i
    have m1 := dL_sound (e + 1) i
    have hmin0 : ((min (dL tab e i) (dL tab (e + 1) i) : ℤ) : ℝ) / S ≤ Dr (xr e i) := by
      rw [div_le_iff₀ hS]; exact le_trans (by exact_mod_cast min_le_left _ _) m0
    have hmin1 : ((min (dL tab e i) (dL tab (e + 1) i) : ℤ) : ℝ) / S ≤ Dr (xr (e + 1) i) := by
      rw [div_le_iff₀ hS]; exact le_trans (by exact_mod_cast min_le_right _ _) m1
    have := mul_le_mul_of_nonneg_right (Dr_lower a b hmin0 hmin1) hS.le
    rw [sub_mul, div_mul_cancel₀ _ hS.ne'] at this
    change ((min (dL tab e i) (dL tab (e + 1) i) - cd (3 * dx * dx) (8 * S) : ℤ) : ℝ) ≤ _
    rw [Int.cast_sub]; linarith
  · refine (Knot.Q_sound s1).1.trans ?_
    have := rq_mono b'
    gcongr
  · have h1 := fd_le ((D.fr : ℤ) * (S - k0.QH)) (b := 1000) (by norm_num)
    refine h1.trans ?_
    have h2 := (Knot.Q_sound s0).2
    have h3 := rq_mono a'
    have h4 : (S - k0.QH : ℝ) ≤ rq x * S := by nlinarith
    push_cast
    calc _ ≤ (D.fr : ℝ) * (rq x * S) / 1000 := by gcongr
      _ = _ := by ring
  · refine (Real.rpow_le_rpow_of_nonpos hx0 a (by norm_num)).trans ?_
    have := s0.w2; rw [x0, ← hS40] at this
    exact_mod_cast this
  · refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hx b (by norm_num))
    have := s1.w1; rw [x1, ← hS40] at this
    exact_mod_cast this

/-! ### One cell -/

/-- Couplings must have positive masses. -/
def Pos (D : Dat) (us : List ℕ) (j : ℕ) (x E : ℝ) : Prop :=
  0 ≤ 1 - rq x + E ∧ 0 < ul x + (mean us (br D) - E) ∧ 0 < (D.fr : ℝ) / 1000 * rq x + (br D j - E)

theorem cell_core {D : Dat} (hg : Glob D) {R : Row} {x : ℝ} (hx : 0 < x) (hR : RowOK D R x) {A C B : ℝ}
    {j : ℕ} (hj : j < 128) {E al ah pr bo : ℤ} (pr0 : 0 ≤ C)
    (al' : (al : ℝ) ≤ A * S) (ah' : A * S ≤ ah) (pr' : (pr : ℝ) = 1024 * (C * 2 ^ 16))
    (bo' : (bo : ℝ) = 1024 * (B * 2 ^ 16))
    (p1 : 0 < R.Q + E) (p2 : 0 < R.u + (al - E)) (p3 : 0 < R.V + ((mkB D j).1 - E)) :
    ∃ e : ℝ, (0 ≤ 1 - rq x + e ∧ 0 < ul x + (A - e) ∧ 0 < (D.fr : ℝ) / 1000 * rq x + (br D j - e)) ∧
      ((if 0 ≤ R.D * pr / 2 ^ 26 + bo * 2 ^ 14 - D.f.getD j 0 * 2 ^ 24
          - (perU tab R.Q E E + perU tab R.u (al - E) (ah - E) + perU tab R.V ((mkB D j).1 - E) ((mkB D j).2 - E)
            - phL tab (mkB D j).1 (mkB D j).2)
        then (R.D * pr / 2 ^ 26 + bo * 2 ^ 14 - D.f.getD j 0 * 2 ^ 24
          - (perU tab R.Q E E + perU tab R.u (al - E) (ah - E) + perU tab R.V ((mkB D j).1 - E) ((mkB D j).2 - E)
            - phL tab (mkB D j).1 (mkB D j).2)) * R.w1 / S
        else (R.D * pr / 2 ^ 26 + bo * 2 ^ 14 - D.f.getD j 0 * 2 ^ 24
          - (perU tab R.Q E E + perU tab R.u (al - E) (ah - E) + perU tab R.V ((mkB D j).1 - E) ((mkB D j).2 - E)
            - phL tab (mkB D j).1 (mkB D j).2)) * R.w0 / S : ℤ) : ℝ)
        ≤ x ^ (-p₀) * (Dr x * C + B - Fr D j - (per (1 - rq x) e + per (ul x) (A - e)
          + per ((D.fr : ℝ) / 1000 * rq x) (br D j - e) - per 1 (br D j))) * S := by
  have hS := S_pos
  obtain ⟨b1, b2⟩ := mkB_sound hg j
  have eE : (E / S : ℝ) * S = E := div_mul_cancel₀ _ hS.ne'
  obtain ⟨t1, t1p⟩ : per (1 - rq x) (E / S) * S ≤ perU tab R.Q E E ∧ 0 < 1 - rq x + E / S :=
    perU_sound hR.Q0 hR.Q' p1 (by rw [eE]) (by rw [eE])
  obtain ⟨t2, t2p⟩ : per (ul x) (A - E / S) * S ≤ perU tab R.u (al - E) (ah - E) ∧
      0 < ul x + (A - E / S) :=
    perU_sound hR.u0 hR.u' p2
      (by rw [sub_mul, eE]; push_cast; linarith) (by rw [sub_mul, eE]; push_cast; linarith)
  obtain ⟨t3, t3p⟩ : per ((D.fr : ℝ) / 1000 * rq x) (br D j - E / S) * S
        ≤ perU tab R.V ((mkB D j).1 - E) ((mkB D j).2 - E) ∧
      0 < (D.fr : ℝ) / 1000 * rq x + (br D j - E / S) :=
    perU_sound hR.V0 hR.V' p3
      (by rw [sub_mul, eE]; push_cast; linarith) (by rw [sub_mul, eE]; push_cast; linarith)
  have t4 := phL_sound (hg.b0 j hj) b1 b2
  refine ⟨(E : ℝ) / S, ⟨t1p.le, t2p, t3p⟩, ?_⟩
  generalize hG : Dr x * C + B - Fr D j - (per (1 - rq x) (E / S) + per (ul x) (A - E / S)
          + per ((D.fr : ℝ) / 1000 * rq x) (br D j - E / S) - per 1 (br D j)) = G
  generalize hgd : R.D * pr / 2 ^ 26 + bo * 2 ^ 14 - D.f.getD j 0 * 2 ^ 24
    - (perU tab R.Q E E + perU tab R.u (al - E) (ah - E) + perU tab R.V ((mkB D j).1 - E) ((mkB D j).2 - E)
      - phL tab (mkB D j).1 (mkB D j).2) = g
  have hS40 : (S : ℝ) = 2 ^ 40 := by norm_num [S]
  have hg' : (g : ℝ) ≤ G * S := by
    have f1 := fd_le (R.D * pr) (b := 2 ^ 26) (by positivity)
    have f2 : ((R.D * pr : ℤ) : ℝ) / ((2 ^ 26 : ℤ) : ℝ) ≤ Dr x * C * S := by
      push_cast; rw [pr']
      calc _ = (R.D : ℝ) * C := by ring
        _ ≤ Dr x * S * C := mul_le_mul_of_nonneg_right hR.D' pr0
        _ = _ := by ring
    have f3 : (bo : ℝ) * 2 ^ 14 = B * S := by rw [bo', hS40]; ring
    have f4 : ((D.f.getD j 0 : ℤ) : ℝ) * 2 ^ 24 = Fr D j * S := by unfold Fr; rw [hS40]; ring
    rw [← hgd]
    push_cast
    push_cast at f1 f2
    rw [← hG]
    linarith
  have hw := Real.rpow_pos_of_pos hx (-p₀)
  split_ifs with h0
  · refine (fd_le _ (by norm_num [S])).trans ?_
    have h0' : (0 : ℝ) ≤ g := by exact_mod_cast h0
    push_cast
    calc (g : ℝ) * R.w1 / S = g * (R.w1 / S) := by ring
      _ ≤ g * x ^ (-p₀) := mul_le_mul_of_nonneg_left hR.w1 h0'
      _ ≤ G * S * x ^ (-p₀) := mul_le_mul_of_nonneg_right hg' hw.le
      _ = _ := by ring
  · refine (fd_le _ (by norm_num [S])).trans ?_
    have h0' : (g : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
    push_cast
    calc (g : ℝ) * R.w0 / S = g * (R.w0 / S) := by ring
      _ ≤ g * x ^ (-p₀) := mul_le_mul_of_nonpos_left hR.w0 h0'
      _ ≤ G * S * x ^ (-p₀) := mul_le_mul_of_nonneg_right hg' hw.le
      _ = _ := by ring

theorem cell_sound {D : Dat} (hg : Glob D) {R : Row} {x : ℝ} (hx : 0 < x) (hR : RowOK D R x) (us : List ℕ)
    (hus : us.length ≤ 7) {j : ℕ} (hj : j < 128) (h : (cell tab D (mkWC tab D) R (segs us 8 0) j).1 = true) :
    ∃ E : ℝ, Pos D us j x E ∧
      ((cell tab D (mkWC tab D) R (segs us 8 0) j).2 : ℝ) ≤ x ^ (-p₀) * Gr D us j x E * S := by
  have hS := S_pos
  have wl : ∀ k < 128, (mkWC tab D).bl.getD k 0 = (mkB D k).1 := fun k hk => by
    simp [mkWC, Array.getD_eq_getD_getElem?, hk]
  have wh : ∀ k < 128, (mkWC tab D).bh.getD k 0 = (mkB D k).2 := fun k hk => by
    simp [mkWC, Array.getD_eq_getD_getElem?, hk]
  have wp : (mkWC tab D).ph.getD j 0 = phL tab (mkB D j).1 (mkB D j).2 := by
    simp [mkWC, Array.getD_eq_getD_getElem?, hj]
  -- averages over the pieces
  have wlt : ∀ U, wdOf us U < 128 := fun U => by
    have : ∀ l : List ℕ, wdOf l U < 2 ^ l.length := by
      intro l; induction l with
      | nil => simp [wdOf]
      | cons t l ih =>
        have : wdOf (t :: l) U = 2 * wdOf l U + if U < t then 1 else 0 := rfl
        rw [this, List.length_cons, pow_succ]; split_ifs <;> omega
    exact (this us).trans_le (by calc 2 ^ us.length ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hus
                                    _ = 128 := by norm_num)
  have sm : ∀ a : ℕ → ℤ, ((((segs us 8 0).map fun s => (s.2 : ℤ) * a s.1).sum : ℤ) : ℝ)
      = 1024 * mean us fun k => (a k : ℝ) := by
    intro a
    have h1 := segs_sum us (fun k => (a k : ℝ)) 8 0 (by norm_num)
    rw [← range_eq_Ico] at h1
    unfold mean
    rw [← h1, mul_div_cancel₀ _ (by norm_num), ← Int.coe_castAddHom, map_list_sum, List.map_map]
    simp [Function.comp_def]
  have mle : ∀ f g : ℕ → ℝ, (∀ k < 128, f k ≤ g k) → mean us f ≤ mean us g := fun f g hfg => by
    unfold mean; gcongr with U _; exact hfg _ (wlt U)
  have msm : ∀ (f : ℕ → ℝ) (c : ℝ), mean us (fun k => f k * c) = mean us f * c := fun f c => by
    unfold mean; rw [← sum_mul]; ring
  unfold cell at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rw [wl j hj, wh j hj, wp] at *
  set al := ((segs us 8 0).map fun s => (s.2 : ℤ) * (mkWC tab D).bl.getD s.1 0).sum / 1024 with hal
  set ah := cd ((segs us 8 0).map fun s => (s.2 : ℤ) * (mkWC tab D).bh.getD s.1 0).sum 1024 with hah
  set pr := ((segs us 8 0).map fun s => (s.2 : ℤ) * D.c.getD (s.1 % 32) 0).sum with hpr
  set bo := ((segs us 8 0).map fun s => (s.2 : ℤ) * D.f.getD s.1 0).sum with hbo
  set E := wit R.Q R.u R.V ah (mkB D j).2
  obtain ⟨⟨p1, p2⟩, p3⟩ := h
  have al' : (al : ℝ) ≤ mean us (br D) * S := by
    refine (fd_le _ (by norm_num)).trans ?_
    rw [sm fun k => (mkWC tab D).bl.getD k 0]; push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num), ← msm]
    exact mle _ _ fun k hk => by rw [wl k hk]; exact (mkB_sound hg k).1
  have ah' : mean us (br D) * S ≤ ah := by
    refine le_trans ?_ (le_cd _ (by norm_num))
    rw [sm fun k => (mkWC tab D).bh.getD k 0]; push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num), ← msm]
    exact mle _ _ fun k hk => by rw [wh k hk]; exact (mkB_sound hg k).2
  have pr' : (pr : ℝ) = 1024 * (mean us (Cr D) * 2 ^ 16) := by
    rw [hpr, sm fun k => D.c.getD (k % 32) 0, ← msm]; congr 2; funext k; unfold Cr; field_simp
  have bo' : (bo : ℝ) = 1024 * (mean us (Fr D) * 2 ^ 16) := by
    rw [hbo, sm fun k => D.f.getD k 0, ← msm]; congr 2; funext k; unfold Fr; field_simp
  have pr0 : 0 ≤ mean us (Cr D) := by
    unfold mean Cr
    refine div_nonneg (sum_nonneg fun U _ => div_nonneg ?_ (by positivity)) (by norm_num)
    exact_mod_cast hg.c0 _
  obtain ⟨e, h1, h2⟩ := cell_core hg hx hR hj pr0 al' ah' pr' bo' p1 p2 p3
  exact ⟨e, h1, h2⟩

end Lower.Fix
