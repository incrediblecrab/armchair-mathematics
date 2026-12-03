```lean
def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

def splitBudget {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some j => if j = i then d i - 1 else d j

theorem splitBudget_decrease {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (d : ι → ℕ)
    (hi : 1 < d i) :
    (∑ j, (splitBudget i d j - 1)) < ∑ j, (d j - 1) := by
  rw [Fintype.sum_option]
  simp only [splitBudget, Nat.sub_self, zero_add]
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases h : j = i <;> simp [h]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp
    omega

theorem splitBudget_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (d w : ι → ℕ) (hi : 1 < d i) :
    (∑ j : Option ι, max 1 (splitBudget i d j) * w (j.elim i id)) =
      ∑ k, max 1 (d k) * w k := by
  rw [Fintype.sum_option]
  change max 1 1 * w i + (∑ k, max 1 (splitBudget i d (some k)) * w k) = _
  rw [max_self, one_mul]
  have hw : (∑ k : ι, if k = i then w i else 0) = w i := by simp
  calc
    _ = (∑ k : ι, if k = i then w i else 0) +
        (∑ k, max 1 (splitBudget i d (some k)) * w k) := by rw [hw]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        have h1 : 1 ≤ d i - 1 := by omega
        have h2 : 1 + (d i - 1) = d i := by omega
        simpa [splitBudget, max_eq_right h1, max_eq_right hi.le, add_mul] using
          congrArg (fun n : ℕ => n * w i) h2
      · simp [splitBudget, hk]

def splitMultiplicity {ι J : Type} [Fintype ι] [Fintype J] (f : J → ι) (d : ι → ℕ) : Prop :=
  ∀ w : ι → ℕ, (∑ j, w (f j)) = ∑ i, max 1 (d i) * w i

theorem splitMultiplicity_size {ι J : Type} [Fintype ι] [Fintype J]
    {f : J → ι} {d : ι → ℕ} (h : splitMultiplicity f d) :
    Fintype.card J = ∑ i, max 1 (d i) := by
  simpa using h (fun _ => 1)

theorem split_counted_lift_of_step
    (step : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ)
      (D : ℕ) (d : ι → ℕ) (i : ι), splitStable p → p.IsHomogeneous D →
      (∀ j, p.degreeOf j ≤ d j) → 1 < d i →
      ∃ q : MvPolynomial (Option ι) ℝ,
        MvPolynomial.rename (fun o : Option ι => o.elim i id) q = p ∧
        splitStable q ∧ q.IsHomogeneous D ∧ ∀ j, q.degreeOf j ≤ splitBudget i d j)
    (D n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ι → ℕ),
      splitStable p → p.IsHomogeneous D → (∀ j, p.degreeOf j ≤ d j) →
      (∑ j, (d j - 1)) = n →
      ∃ (J : Type) (inst : Fintype J) (f : J → ι) (Q : MvPolynomial J ℝ),
        MvPolynomial.rename f Q = p ∧ splitStable Q ∧ Q.IsHomogeneous D ∧
        (∀ j, Q.degreeOf j ≤ 1) ∧ @splitMultiplicity ι J _ inst f d := by
  classical
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro ι _ p d hs hh hd hn
  by_cases hb : ∀ j, d j ≤ 1
  · refine ⟨ι, inferInstance, id, p, MvPolynomial.rename_id_apply _, hs, hh,
      fun j => (hd j).trans (hb j), ?_⟩
    intro w
    apply Finset.sum_congr rfl
    intro j _
    simp [max_eq_left (hb j)]
  push_neg at hb
  obtain ⟨i, hi⟩ := hb
  obtain ⟨q, hq, hqs, hqh, hqd⟩ := step p D d i hs hh hd hi
  let d' := splitBudget i d
  let π := fun o : Option ι => o.elim i id
  have hlt : (∑ j, (d' j - 1)) < n := by
    rw [← hn]
    exact splitBudget_decrease i d hi
  obtain ⟨J, instJ, f, Q, hQ, hS, hH, hD, hW⟩ :=
    ih _ hlt (Option ι) q d' hqs hqh hqd rfl
  refine ⟨J, instJ, π ∘ f, Q, ?_, hS, hH, hD, ?_⟩
  · rw [← MvPolynomial.rename_rename, hQ]
    exact hq
  · intro w
    exact (hW (w ∘ π)).trans (splitBudget_weight i d w hi)
```
