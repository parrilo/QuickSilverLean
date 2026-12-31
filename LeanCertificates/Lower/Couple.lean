import LeanCertificates.Lower.Step

/-! # Moving weight between rates in one step

A kernel that keeps `N` invariant and has an independent part is compared with a coupling of
`(1 + a) N` to `(1 + b) N`. The densities `ρ'`, `ρ` are averages of `1 + a`, `1 + b` over an
auxiliary field; the last bracket averages to zero, so no convexity is needed later. -/

open Finset

namespace Lower

/-- `y φ(t / y)` with `φ(t) = (1 + t) log (1 + t) - t`. -/
noncomputable def per (y t : ℝ) : ℝ := (y + t) * Real.log ((y + t) / y) - t

theorem gibbs {M k x : ℝ} (hM : 0 ≤ M) (hk : 0 < k) (hx : 0 < x) :
    M * Real.log x ≤ M * Real.log (M / k) + k * x - M := by
  rcases hM.eq_or_lt with rfl | hM
  · simp; positivity
  · have h := Real.log_le_sub_one_of_pos (show 0 < k * x / M by positivity)
    have e : Real.log x = Real.log (M / k) + Real.log (k * x / M) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h2 := mul_le_mul_of_nonneg_left h hM.le
    have e2 : M * (k * x / M - 1) = k * x - M := by field_simp
    rw [e, mul_add]; linarith

theorem gibbs' {M x : ℝ} (hM : 0 ≤ M) (hx : 0 < x) : M * Real.log x ≤ M * x - M := by
  have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hM; linarith

/-- The reference may be decreased. -/
theorem per_anti {y y' t : ℝ} (hy : 0 < y) (hyy : y ≤ y') (ht : 0 ≤ y + t) :
    per y' t ≤ per y t := by
  have hy' : 0 < y' := hy.trans_le hyy
  have h1 := gibbs (k := y') (x := y' / y) (show 0 ≤ y' + t by linarith) hy' (by positivity)
  unfold per
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]
    have hs : 0 ≤ y' + t := by linarith
    have : Real.log ((y' + t) / y') ≤ 0 :=
      Real.log_nonpos (by positivity) (by rw [div_le_one hy']; linarith)
    have := mul_nonpos_of_nonneg_of_nonpos hs this
    simp; linarith
  · have hy't : 0 < y' + t := by linarith
    have hA : (y' + t) * Real.log ((y' + t) / y') ≤ (y + t) * Real.log ((y + t) / y) := by
      have l1 := Real.log_le_sub_one_of_pos (show 0 < (y' + t) * y / (y' * (y + t)) by positivity)
      have e1 : Real.log ((y' + t) * y / (y' * (y + t)))
          = Real.log ((y' + t) / y') - Real.log ((y + t) / y) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      have l2 := Real.log_le_sub_one_of_pos (show 0 < (y' + t) / y' by positivity)
      have m1 := mul_le_mul_of_nonneg_left l1 h0.le
      have m2 := mul_le_mul_of_nonneg_left l2 (sub_nonneg.2 hyy)
      rw [e1] at m1
      have e2 : (y + t) * ((y' + t) * y / (y' * (y + t)) - 1) + (y' - y) * ((y' + t) / y' - 1) = 0 := by
        field_simp; ring
      nlinarith
    linarith

theorem marg {ι : Type*} {A : Finset ι} (M : ι → ι → ℝ) (γ α x y : ι → ℝ)
    (hx : ∀ i ∈ A, ∑ j ∈ A, M i j = x i) (hy : ∀ j ∈ A, ∑ i ∈ A, M i j = y j) :
    ∑ i ∈ A, ∑ j ∈ A, M i j * (γ j + α i) = ∑ j ∈ A, y j * γ j + ∑ i ∈ A, x i * α i := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun j hj => by rw [← sum_mul, hy j hj]
  · exact sum_congr rfl fun i hi => by rw [← sum_mul, hx i hi]

theorem couple {ι : Type*} [DecidableEq ι] {A : Finset ι} {N q r u w a b e F G ρ ρ' : ι → ℝ}
    {κ : ι → ι → ℝ}
    (hN : ∀ i ∈ A, 0 < N i) (hq : ∀ i ∈ A, 0 < q i) (hqr : ∀ i ∈ A, q i + r i = 1)
    (hu : ∀ i ∈ A, 0 < u i) (hw : ∀ i ∈ A, 0 < w i)
    (hF : ∀ i ∈ A, 0 < F i) (hG : ∀ i ∈ A, 0 < G i) (hρ : ∀ i ∈ A, 0 < ρ i) (hρ' : ∀ i ∈ A, 0 < ρ' i)
    (hb : ∀ i ∈ A, 0 < 1 + b i)
    (row : ∀ i ∈ A, ∑ j ∈ A, κ i j = r i) (col : ∀ j ∈ A, ∑ i ∈ A, N i * κ i j = N j * r j)
    (hm : ∑ i ∈ A, N i * u i = ∑ i ∈ A, N i * w i)
    (low : ∀ i ∈ A, ∀ j ∈ A, N i * u i * (N j * w j) ≤ N i * κ i j * ∑ i ∈ A, N i * u i)
    (hab : ∑ i ∈ A, N i * a i = ∑ i ∈ A, N i * b i)
    (h1 : ∀ i ∈ A, 0 ≤ q i + e i) (h2 : ∀ i ∈ A, 0 < u i + (a i - e i))
    (h3 : ∀ i ∈ A, 0 < w i + (b i - e i)) :
    ∑ j ∈ A, N j * ((1 + b j) * (Real.log (F j) - Real.log (ρ j)) + per 1 (b j)
        - per (q j) (e j) - per (u j) (a j - e j) - per (w j) (b j - e j))
      + (∑ i ∈ A, N i * (1 + a i) - ∑ j ∈ A, (1 + b j) / ρ j *
          ∑ i ∈ A, N i * (ρ' i / G i) * (((if i = j then q i else 0) + κ i j) * F j))
      ≤ ∑ i ∈ A, N i * ((1 + a i) * (Real.log (G i) - Real.log (ρ' i))) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  set m₀ := ∑ i ∈ A, N i * u i with hm₀
  have hm0 : 0 < m₀ := sum_pos (fun i hi => mul_pos (hN i hi) (hu i hi)) hA
  let U : ι → ℝ := fun i => N i * (u i + (a i - e i))
  let W : ι → ℝ := fun i => N i * (w i + (b i - e i))
  have hU : ∀ i ∈ A, 0 < U i := fun i hi => mul_pos (hN i hi) (h2 i hi)
  have hW : ∀ i ∈ A, 0 < W i := fun i hi => mul_pos (hN i hi) (h3 i hi)
  set m := ∑ i ∈ A, U i with hmU
  have hm' : 0 < m := sum_pos hU hA
  have hmW : ∑ i ∈ A, W i = m := by
    simp only [hmU, U, W, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]; linarith
  let X : ι → ι → ℝ := fun i j => (F j * (1 + b j) / ρ j) * (ρ' i / G i)
  have hX : ∀ i ∈ A, ∀ j ∈ A, 0 < X i j := fun i hi j hj =>
    mul_pos (div_pos (mul_pos (hF j hj) (hb j hj)) (hρ j hj)) (div_pos (hρ' i hi) (hG i hi))
  let α : ι → ℝ := fun i => Real.log (G i) - Real.log (ρ' i)
  let γ : ι → ℝ := fun j => Real.log (F j) - Real.log (ρ j) + Real.log (1 + b j)
  have lX : ∀ i ∈ A, ∀ j ∈ A, Real.log (X i j) = γ j - α i := fun i hi j hj => by
    have := (hF j hj).ne'; have := (hb j hj).ne'; have := (hρ j hj).ne'
    have := (hρ' i hi).ne'; have := (hG i hi).ne'
    simp only [X, γ, α]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  let R : ι → ι → ℝ := fun i j => N i * κ i j - N i * u i * (N j * w j) / m₀
  have hR : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ R i j := fun i hi j hj => by
    simp only [R]; rw [sub_nonneg, div_le_iff₀ hm0]; exact low i hi j hj
  -- the three families of atoms
  have s1 : ∀ i ∈ A, N i * (q i + e i) * (γ i - α i)
      ≤ N i * (per (q i) (e i) + e i) + N i * q i * X i i - N i * (q i + e i) := fun i hi => by
    have hn := hN i hi; have hqi := hq i hi
    have := gibbs (k := N i * q i) (mul_nonneg hn.le (h1 i hi)) (mul_pos hn hqi) (hX i hi i hi)
    rw [lX i hi i hi, mul_div_mul_left _ _ hn.ne'] at this
    unfold per; linarith
  have s2 : ∀ i ∈ A, ∀ j ∈ A, R i j * (γ j - α i) ≤ R i j * X i j - R i j := fun i hi j hj => by
    rw [← lX i hi j hj]; exact gibbs' (hR i hi j hj) (hX i hi j hj)
  have s3 : ∀ i ∈ A, ∀ j ∈ A, U i * W j / m * (γ j - α i)
      ≤ U i * W j / m * (Real.log ((u i + (a i - e i)) / u i) + Real.log ((w j + (b j - e j)) / w j)
          - Real.log (m / m₀)) + N i * u i * (N j * w j) / m₀ * X i j - U i * W j / m :=
    fun i hi j hj => by
    have hn := hN i hi; have hnj := hN j hj; have hui := hu i hi; have hwj := hw j hj
    have := h2 i hi; have := h3 j hj
    have hk : 0 < N i * u i * (N j * w j) / m₀ := by positivity
    have h := gibbs (div_nonneg (mul_pos (hU i hi) (hW j hj)).le hm'.le) hk (hX i hi j hj)
    rw [lX i hi j hj] at h
    have e1 : U i * W j / m / (N i * u i * (N j * w j) / m₀)
        = (u i + (a i - e i)) / u i * ((w j + (b j - e j)) / w j) / (m / m₀) := by
      simp only [U, W]; field_simp
    rw [e1, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    exact h
  have S1 := sum_le_sum s1
  have S2 := sum_le_sum fun i hi => sum_le_sum (s2 i hi)
  have S3 := sum_le_sum fun i hi => sum_le_sum (s3 i hi)
  -- marginals
  have Rrow : ∀ i ∈ A, ∑ j ∈ A, R i j = N i * r i - N i * u i := fun i hi => by
    have : ∑ j ∈ A, N i * u i * (N j * w j) / m₀ = N i * u i := by
      rw [← Finset.sum_div, ← mul_sum, ← hm]; field_simp
    simp only [R]; rw [sum_sub_distrib, this, ← mul_sum, row i hi]
  have Rcol : ∀ j ∈ A, ∑ i ∈ A, R i j = N j * r j - N j * w j := fun j hj => by
    have : ∑ i ∈ A, N i * u i * (N j * w j) / m₀ = N j * w j := by
      rw [← Finset.sum_div, ← sum_mul, ← hm₀]; field_simp
    simp only [R]; rw [sum_sub_distrib, this, col j hj]
  have Prow : ∀ i ∈ A, ∑ j ∈ A, U i * W j / m = U i := fun i _ => by
    rw [← Finset.sum_div, ← mul_sum, hmW]; field_simp
  have Pcol : ∀ j ∈ A, ∑ i ∈ A, U i * W j / m = W j := fun j _ => by
    rw [← Finset.sum_div, ← sum_mul, ← hmU]; field_simp
  have L2 := marg R γ (fun i => -α i) _ _ Rrow Rcol
  have L3 := marg (fun i j => U i * W j / m) γ (fun i => -α i) _ _ Prow Pcol
  have L4 := marg (fun i j => U i * W j / m) (fun j => Real.log ((w j + (b j - e j)) / w j))
    (fun i => Real.log ((u i + (a i - e i)) / u i) - Real.log (m / m₀)) _ _ Prow Pcol
  have hlog : m - m₀ ≤ m * Real.log (m / m₀) := by
    have := gibbs (k := m₀) (x := 1) hm'.le hm0 one_pos
    simp at this; linarith
  -- the total mass of the comparison kernel
  have hK : ∑ j ∈ A, (1 + b j) / ρ j *
          ∑ i ∈ A, N i * (ρ' i / G i) * (((if i = j then q i else 0) + κ i j) * F j)
      = ∑ i ∈ A, N i * q i * X i i + ∑ i ∈ A, ∑ j ∈ A, R i j * X i j
        + ∑ i ∈ A, ∑ j ∈ A, N i * u i * (N j * w j) / m₀ * X i j := by
    have e1 : ∀ i ∈ A, N i * q i * X i i = ∑ j ∈ A, N i * (if i = j then q i else 0) * X i j :=
      fun i hi => by simp [mul_ite, ite_mul, sum_ite_eq, hi]
    rw [sum_congr rfl e1, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun j _ => mul_sum _ _ _,
      sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [R, X]; ring
  simp only [sum_sub_distrib, sum_add_distrib, sum_congr rfl Rrow, sum_congr rfl Prow, ← hmU]
    at S1 S2 S3
  have L4' : ∑ i ∈ A, ∑ j ∈ A, U i * W j / m * (Real.log ((u i + (a i - e i)) / u i)
      + Real.log ((w j + (b j - e j)) / w j) - Real.log (m / m₀))
      = ∑ j ∈ A, W j * Real.log ((w j + (b j - e j)) / w j)
        + ∑ i ∈ A, U i * Real.log ((u i + (a i - e i)) / u i) - m * Real.log (m / m₀) := by
    rw [hmU, sum_mul, add_sub_assoc, ← sum_sub_distrib, ← hmU]
    simp only [← mul_sub]
    rw [← L4]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [← sub_eq_add_neg] at L2 L3
  have M0 : ∑ i ∈ A, N i * (q i + e i) * (γ i - α i) + (∑ j ∈ A, (N j * r j - N j * w j) * γ j
        + ∑ i ∈ A, (N i * r i - N i * u i) * -α i) + (∑ j ∈ A, W j * γ j + ∑ i ∈ A, U i * -α i)
      = ∑ j ∈ A, N j * ((1 + b j) * (Real.log (F j) - Real.log (ρ j)) + per 1 (b j) + b j)
        - ∑ i ∈ A, N i * ((1 + a i) * (Real.log (G i) - Real.log (ρ' i))) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have : r i = 1 - q i := by linarith [hqr i hi]
    simp only [U, W, γ, α, per, div_one, this]; ring
  have M1 : ∑ i ∈ A, N i * (per (q i) (e i) + e i) + (∑ j ∈ A, W j * Real.log ((w j + (b j - e j)) / w j)
        + ∑ i ∈ A, U i * Real.log ((u i + (a i - e i)) / u i))
      = ∑ j ∈ A, N j * (per (q j) (e j) + per (u j) (a j - e j) + per (w j) (b j - e j)
          + (a j + b j - e j)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [U, W, per]; ring
  have M2 : ∑ i ∈ A, N i * (q i + e i) + (∑ i ∈ A, (N i * r i - N i * u i)) + m
      = ∑ i ∈ A, N i * (1 + a i) := by
    rw [hmU]; simp only [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have : r i = 1 - q i := by linarith [hqr i hi]
    simp only [U, this]; ring
  have M3 : ∑ j ∈ A, N j * (a j + b j - e j) = m - m₀ + ∑ j ∈ A, N j * b j := by
    rw [hmU, hm₀, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [U]; ring
  rw [hK]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at *
  linarith

end Lower
