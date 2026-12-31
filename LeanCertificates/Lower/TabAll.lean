import LeanCertificates.Lower.TabStat
import LeanCertificates.Lower.TabRun0
import LeanCertificates.Lower.TabRun1
import LeanCertificates.Lower.TabRun2
import LeanCertificates.Lower.TabRun3
import LeanCertificates.Lower.Grid

/-! # The value of the table -/

open Finset

namespace Lower.Fix

local notation "W₀" => mkWC tab dat
local notation "V₀" => tailVec tab dat (mkWC tab dat)

noncomputable def tl (a : ℕ) : ℝ := Real.log ((10240 + 7 * a) / 10240)

theorem binE_le {e : ℕ} {m b : ℤ} (hm : binM tab dat W₀ V₀ e = some m) (hb : binE tab dat W₀ V₀ e = some b) :
    (b : ℝ) ≤ m * (tl (e + 1) - tl e) := by
  have hS := S_pos
  unfold binE at hb
  rw [hm, Option.map_some, Option.some.injEq] at hb
  have h1 := logL_sound (n := 10240 + 7 * (e + 1)) (m := 10240 + 7 * e) (by omega) (by omega)
  have h2 := logU_sound (n := 10240 + 7 * (e + 1)) (m := 10240 + 7 * e) (by omega) (by omega)
  have e1 : Real.log (((10240 + 7 * (e + 1) : ℕ) : ℝ) / ((10240 + 7 * e : ℕ) : ℝ)) = tl (e + 1) - tl e := by
    unfold tl
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; push_cast; field_simp
  rw [e1] at h1 h2
  rw [← hb]
  split_ifs with h0
  · refine (fd_le _ (by norm_num [S])).trans ?_
    have h0' : (0 : ℝ) ≤ m := by exact_mod_cast h0
    rw [div_le_iff₀ hS]; push_cast at h1 ⊢
    have := mul_le_mul_of_nonneg_left h1 h0'
    linarith
  · refine (fd_le _ (by norm_num [S])).trans ?_
    have h0' : (m : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
    rw [div_le_iff₀ hS]; push_cast at h2 ⊢
    have := mul_le_mul_of_nonpos_left h2 h0'
    linarith

theorem totE_sound (a : ℕ) (n : ℕ) : ∀ s, totE tab dat W₀ V₀ a n = some s → ∃ m : ℕ → ℤ,
    (∀ i < n, binM tab dat W₀ V₀ (a + i) = some (m (a + i))) ∧
      (s : ℝ) ≤ ∑ i ∈ range n, (m (a + i) : ℝ) * (tl (a + i + 1) - tl (a + i)) := by
  induction n with
  | zero => intro s h; rw [totE, Option.some.injEq] at h; subst h; exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro s h
    rw [totE, Option.bind_eq_some_iff] at h
    obtain ⟨s', h1, h2⟩ := h
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨b, h2, h3⟩ := h2
    obtain ⟨m, m1, m2⟩ := ih s' h1
    obtain ⟨m', hm'⟩ : ∃ m', binM tab dat W₀ V₀ (a + n) = some m' := by
      unfold binE at h2; rw [Option.map_eq_some_iff] at h2; obtain ⟨m', h, -⟩ := h2; exact ⟨m', h⟩
    have h4 := binE_le hm' h2
    have hne : ∀ i < n, Function.update m (a + n) m' (a + i) = m (a + i) := fun i hi =>
      Function.update_of_ne (by omega) _ _
    refine ⟨Function.update m (a + n) m', fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [hne i h]; exact m1 i h
      · rw [Function.update_self]; exact hm'
    · rw [sum_range_succ, sum_congr rfl fun i hi => by rw [hne i (mem_range.1 hi)], Function.update_self, ← h3]
      push_cast; linarith

theorem table_bins : ∃ m : ℕ → ℤ, (∀ e < 1024, binM tab dat W₀ V₀ e = some (m e)) ∧
    (26134300053 : ℝ) ≤ ∑ e ∈ range 1024, (m e : ℝ) * (tl (e + 1) - tl e) := by
  obtain ⟨m0, a0, b0⟩ := totE_sound _ _ _ run0
  obtain ⟨m1, a1, b1⟩ := totE_sound _ _ _ run1
  obtain ⟨m2, a2, b2⟩ := totE_sound _ _ _ run2
  obtain ⟨m3, a3, b3⟩ := totE_sound _ _ _ run3
  let m : ℕ → ℤ := fun e => if e < 256 then m0 e else if e < 512 then m1 e else if e < 768 then m2 e else m3 e
  have c0 : ∀ i < 256, m (0 + i) = m0 (0 + i) := fun i hi => by simp only [m]; rw [ite_eq_left (by omega)]
  have c1 : ∀ i < 256, m (256 + i) = m1 (256 + i) := fun i hi => by
    simp only [m]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have c2 : ∀ i < 256, m (512 + i) = m2 (512 + i) := fun i hi => by
    simp only [m]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have c3 : ∀ i < 256, m (768 + i) = m3 (768 + i) := fun i hi => by
    simp only [m]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨m, fun e he => ?_, ?_⟩
  · rcases lt_or_ge e 256 with h | h
    · have := a0 e h; rw [← c0 e h, zero_add] at this; exact this
    rcases lt_or_ge e 512 with h' | h'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [c1 i (by omega)]; exact a1 i (by omega)
    rcases lt_or_ge e 768 with h'' | h''
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [c2 i (by omega)]; exact a2 i (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h''
      rw [c3 i (by omega)]; exact a3 i (by omega)
  · rw [← sum_range_add_sum_Ico _ (show 768 ≤ 1024 by norm_num), ← sum_range_add_sum_Ico _ (show 512 ≤ 768 by norm_num),
      ← sum_range_add_sum_Ico _ (show 256 ≤ 512 by norm_num), sum_Ico_eq_sum_range _ 256, sum_Ico_eq_sum_range _ 512,
      sum_Ico_eq_sum_range _ 768]
    rw [sum_congr rfl fun i hi => by rw [← c0 i (mem_range.1 hi)]] at b0
    rw [sum_congr rfl fun i hi => by rw [← c1 i (mem_range.1 hi)]] at b1
    rw [sum_congr rfl fun i hi => by rw [← c2 i (mem_range.1 hi)]] at b2
    rw [sum_congr rfl fun i hi => by rw [← c3 i (mem_range.1 hi)]] at b3
    simp only [zero_add] at b0
    norm_num at b0 b1 b2 b3 ⊢
    linarith

theorem tl_mono : Monotone tl := fun a b h => by
  unfold tl
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr

theorem tl_zero : tl 0 = 0 := by unfold tl; norm_num
theorem tl_last : tl 1024 = Real.log (17 / 10) := by unfold tl; norm_num

/-- **The value of the table**, on the points of a fine grid. -/
theorem table_grid : ∃ (m : ℕ → ℤ) (C : ℝ), (∀ e < 1024, binM tab dat W₀ V₀ e = some (m e)) ∧ 0 ≤ C ∧
    ∀ (l : ℝ) (N : ℕ) (g : ℕ → ℝ), 0 < l → l * N = Real.log (17 / 10) →
      (∀ e < 1024, ∀ k : ℕ, tl e ≤ l * k → l * k < tl (e + 1) → (m e : ℝ) / S - 1 / 40000 ≤ g k) →
      23754 / 1000000 - C * l ≤ l * ∑ k ∈ range N, g k := by
  obtain ⟨m, h1, h2⟩ := table_bins
  refine ⟨m, ∑ a ∈ range 1024, |(m a : ℝ) / S - 1 / 40000|, h1, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro l N g hl hN hg
  have h3 := bins (s := 0) (g := g) hl tl_mono tl_zero.ge 1024 (h := fun a => (m a : ℝ) / S - 1 / 40000)
    (fun a ha k k1 k2 => hg a ha k (by linarith) (by linarith))
  have e0 : kx 0 l (tl 0) = 0 := by rw [tl_zero]; simp [kx]
  have e1 : kx 0 l (tl 1024) = N := by
    rw [tl_last, ← hN, kx, sub_zero, mul_div_cancel_left₀ _ hl.ne', Nat.ceil_natCast]
  rw [e0, e1, ← range_eq_Ico] at h3
  have e2 : ∑ a ∈ range 1024, ((m a : ℝ) / S - 1 / 40000) * (tl (a + 1) - tl a)
      = (∑ a ∈ range 1024, (m a : ℝ) * (tl (a + 1) - tl a)) / S - 1 / 40000 * Real.log (17 / 10) := by
    have := sum_range_sub tl 1024
    rw [tl_last, tl_zero, sub_zero] at this
    rw [← this, mul_sum, Finset.sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e2] at h3
  have e3 : Real.log (17 / 10) ≤ 6 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 / 10 by norm_num)
    norm_num at this ⊢; linarith
  have e4 : (23769 / 1000000 : ℝ) ≤ (∑ a ∈ range 1024, (m a : ℝ) * (tl (a + 1) - tl a)) / S := by
    rw [le_div_iff₀ S_pos]; refine le_trans ?_ h2; norm_num [S]
  linarith

end Lower.Fix
