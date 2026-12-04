```lean
section HCRootedCuts

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] [CharP R 2]

def hcSpans (ρ : I) (σ : Equiv.Perm I) : Prop :=
  ∀ e : I → Bool, e ρ = true → (∀ i, e (σ i) = e i) → ∀ j, e j = true

open scoped Classical in
theorem hcRootColorFilter (ρ : I) (σ : Equiv.Perm I) (w : R) :
    (∑ e : I → Bool, if e ρ = true ∧ (∀ i, e (σ i) = e i) then w else 0) =
      if hcSpans ρ σ then w else 0 := by
  classical
  by_cases H : hcSpans ρ σ
  · rw [if_pos H, Finset.sum_eq_single (fun _ : I => true)]
    · simp
    · intro e _ he
      apply if_neg
      intro h
      exact he (funext (H e h.1 h.2))
    · simp
  · rw [if_neg H]
    unfold hcSpans at H
    obtain ⟨c, hn⟩ := Classical.not_forall.mp H
    have hroot : c ρ = true := by
      by_contra h
      exact hn (fun hc => (h hc).elim)
    have hstep : ∀ i, c (σ i) = c i := by
      by_contra h
      exact hn (fun _ hc => (h hc).elim)
    have hnot : ¬ ∀ j, c j = true := fun h => hn (fun _ _ => h)
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hnot
    let flip (e : I → Bool) (i : I) := if c i = true then e i else !(e i)
    let good (e : I → Bool) : Prop := e ρ = true ∧ ∀ i, e (σ i) = e i
    have hp {e : I → Bool} (h : good e) : good (flip e) := by
      refine ⟨?_, fun i => ?_⟩
      · simpa only [flip, if_pos hroot] using h.1
      · simp only [flip, hstep i, h.2 i]
    have inv (e : I → Bool) : flip (flip e) = e := by
      funext i
      by_cases hi : c i = true <;> simp [flip, hi]
    change (∑ e : I → Bool, if good e then w else 0) = 0
    apply Finset.sum_ninvolution flip
    · intro e
      have hh : good (flip e) ↔ good e := by
        constructor
        · intro h
          simpa only [inv] using hp h
        · exact hp
      simp only [hh, CharTwo.add_self_eq_zero]
    · intro e _ he
      have h := congrFun he j
      cases hv : e j <;> simp [flip, hj, hv] at h
    · simp
    · exact inv

def hcCutMat (A : Matrix I I R) (e : I → Bool) : Matrix I I R :=
  fun i j => if e i = e j then A i j else 0

open scoped Classical in
theorem hcRootedCutDet (A : Matrix I I R) (ρ : I) :
    (∑ e : I → Bool, if e ρ = true then (hcCutMat A e).det else 0) =
      ∑ σ : Equiv.Perm I, if hcSpans ρ σ then ∏ i, A (σ i) i else 0 := by
  classical
  have hsign (σ : Equiv.Perm I) (a : R) : Equiv.Perm.sign σ • a = a := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.smul_def, CharTwo.neg_eq]
  calc
    _ = ∑ e : I → Bool, ∑ σ : Equiv.Perm I,
        if e ρ = true ∧ (∀ i, e (σ i) = e i) then ∏ i, A (σ i) i else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hr : e ρ = true
      · rw [if_pos hr, Matrix.det_apply]
        apply Finset.sum_congr rfl
        intro σ _
        rw [hsign]
        by_cases h : ∀ i, e (σ i) = e i
        · rw [if_pos ⟨hr, h⟩]
          exact Finset.prod_congr rfl fun i _ => if_pos (h i)
        · rw [if_neg (fun hh => h hh.2)]
          obtain ⟨j, hj⟩ := Classical.not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      · simp [hr]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => hcRootColorFilter ρ σ _

end HCRootedCuts
```
