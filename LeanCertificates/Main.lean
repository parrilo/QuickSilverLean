import LeanCertificates.Recursion

/-!
# From a certified recursion to a rate

`rate_of_system` combines the recursion with the endgame. It needs a `Rec.System`: joins that
are sound, templates for small blocks, and the work inequalities. `Rate1363.lean` supplies one.
-/

open Finset

namespace Rec

theorem ex_eq_sum (L : WLaw) (φ : Draw → ℝ) :
    ex L φ = ∑ i : Fin L.length, L[i].1 * φ L[i].2 := by
  unfold ex
  rw [← Fin.sum_univ_fun_getElem L fun a => a.1 * φ a.2]
  rfl

/-- View a list law of total weight one as a `Law`. -/
def IsLaw.toLaw {S : ℝ} {L : WLaw} (h : IsLaw S L) : Law where
  n := L.length
  p := fun i => L[i].1
  h := fun i => L[i].2.1
  p_nonneg := fun i => h.nonneg _ (List.getElem_mem _)
  p_sum := by
    have := h.total
    rw [ex_eq_sum] at this
    simpa using this
  h_nonneg := fun i => h.steps _ (List.getElem_mem _)

/-- The relaxed primitive of the root state, for list laws. -/
def RootIneq (d S : ℝ) (L : WLaw) : Prop := ∀ h : IsLaw S L, h.toLaw.Primitive d S

theorem rate_of_system {σ : Type*} {V : σ → ℝ → WLaw → Prop} {γ K κ A Q ρ d : ℝ}
    (Y : System σ V (1 / γ) K κ A 10 Q ρ) (root : σ)
    (hroot : ∀ S L, V root S L → RootIneq d S L) (hprice : Y.price root ≤ 1)
    (hγ : 0 < γ) (hK : 0 < K) (hκ : A ≤ κ) (hQ : 0 < Q) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hd : d ≤ 1) : RandomizedGDRate γ := by
  refine rate_of_good (Q := Q + 1) hK hγ hd fun S hS => ?_
  have hSQ : Q < S := by linarith
  have hS0 : 0 < S := hQ.trans hSQ
  obtain ⟨L, h1, h2, h3⟩ :=
    Y.exists_law (by positivity) hK.le hκ hQ hρ0 hρ root S hS0
  rcases h3 with ⟨h, _⟩ | ⟨_, h3⟩
  · linarith
  refine ⟨h1.toLaw, fun i => L[i].2.2, fun i => h1.mass _ (List.getElem_mem _),
    hroot S L h2 h1, fun i => (h1.len _ (List.getElem_mem _)).le, ?_⟩
  rw [ex_eq_sum] at h3
  have h4 : K * S ^ (1 / γ) * Y.price root ≤ K * S ^ (1 / γ) :=
    mul_le_of_le_one_right (mul_nonneg hK.le (Real.rpow_nonneg hS0.le _)) hprice
  exact h3.trans (by linarith)

end Rec
