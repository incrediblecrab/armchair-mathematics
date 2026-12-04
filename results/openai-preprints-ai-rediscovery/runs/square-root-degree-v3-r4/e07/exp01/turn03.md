```lean
namespace BernsteinSim

private def flip {n : ℕ} (i : Fin n) (x : Cube (Fin n)) (j : Fin n) : Bool :=
  if j = i then !(x j) else x j

private def flipEquiv {n : ℕ} (i : Fin n) : Cube (Fin n) ≃ Cube (Fin n) where
  toFun := flip i
  invFun := flip i
  left_inv x := by funext j; by_cases h : j = i <;> simp [flip, h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [flip, h]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem sign_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem cross {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (∑ x : Cube (Fin n), sign (x i) * sign (x j)) = 0 := by
  have e := (flipEquiv i).sum_comp (fun x => sign (x i) * sign (x j))
  have hh (x : Cube (Fin n)) :
      sign (flipEquiv i x i) * sign (flipEquiv i x j) = -(sign (x i) * sign (x j)) := by
    change sign (flip i x i) * sign (flip i x j) = _
    simp [flip, hij.symm, sign_not]
  simp only [hh, Finset.sum_neg_distrib] at e
  linarith

noncomputable def score {n : ℕ} (x : Cube (Fin n)) : ℝ := ∑ i, sign (x i)

private theorem score_sq (n : ℕ) :
    (∑ x : Cube (Fin n), (score x)^2) = (Fintype.card (Cube (Fin n)) : ℝ) * n := by
  classical
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube (Fin n), sign (x i) * sign (x j) := by
      simp only [score, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [sign_self]
      · simp [h, cross i j h]
    _ = _ := by simp [mul_comm]

theorem singleton_as_score {n : ℕ} (f : Cube (Fin n) → ℝ) :
    singletonSum f = average (fun x => f x * score x) := by
  classical
  unfold singletonSum fourierCoeff average
  simp only [character, Finset.prod_singleton]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [score, Finset.mul_sum]

theorem score_bound {m : ℕ} (s : Cube (Fin m) → ℝ)
    (hs : ∀ x, -1 ≤ s x ∧ s x ≤ 1) : |singletonSum s| ≤ Real.sqrt m := by
  classical
  have hff : (∑ x : Cube (Fin m), (s x)^2) ≤ (Fintype.card (Cube (Fin m)) : ℝ) := calc
    _ ≤ ∑ _x : Cube (Fin m), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨hl, hu⟩ := hs x
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + s x by linarith)]
    _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s score
  rw [score_sq] at hcs
  have hu := hcs.trans (mul_le_mul_of_nonneg_right hff (by positivity))
  have hN : 0 < (Fintype.card (Cube (Fin m)) : ℝ) := by positivity
  have hsq : (singletonSum s)^2 ≤ (m : ℝ) := by
    rw [singleton_as_score, average, ← div_eq_inv_mul, div_pow, div_le_iff₀ (sq_pos_of_pos hN)]
    nlinarith only [hu]
  calc
    _ = Real.sqrt ((singletonSum s)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

noncomputable def biasMean {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) : ℝ :=
  average fun x => f x * ∏ i, (1 + t * sign (x i))

private theorem sum_deriv {α : Type*} (S : Finset α) (F : α → ℝ → ℝ) (d : α → ℝ)
    (hf : ∀ i ∈ S, HasDerivAt (F i) (d i) 0) :
    HasDerivAt (fun t => ∑ i ∈ S, F i t) (∑ i ∈ S, d i) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem prod_deriv {n : ℕ} (S : Finset (Fin n)) (x : Cube (Fin n)) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ S, (1 + t * sign (x i))) (∑ i ∈ S, sign (x i)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | @insert i S hi ih =>
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const (sign (x i)))
    simpa [hi] using h.mul ih

theorem bias_deriv {n : ℕ} (f : Cube (Fin n) → ℝ) :
    HasDerivAt (biasMean f) (singletonSum f) 0 := by
  rw [singleton_as_score]
  unfold biasMean average
  apply HasDerivAt.const_mul
  apply sum_deriv
  intro x _
  exact (prod_deriv Finset.univ x).const_mul _

theorem simulation_bound {n m : ℕ} (f : Cube (Fin n) → ℝ) (s : Cube (Fin m) → ℝ)
    (hs : ∀ x, -1 ≤ s x ∧ s x ≤ 1)
    (he : (fun t : ℝ => biasMean f (t / 2)) =ᶠ[nhds 0] biasMean s) :
    |singletonSum f| ≤ 2 * Real.sqrt m := by
  have h0 : HasDerivAt (biasMean f) (singletonSum f) ((0 : ℝ) / 2) := by
    simpa using bias_deriv f
  have hd : HasDerivAt (fun t : ℝ => biasMean f (t / 2)) (singletonSum f * (1 / 2)) 0 :=
    h0.comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
  have hv := (hd.congr_of_eventuallyEq he.symm).unique (bias_deriv s)
  have hb := score_bound s hs
  rw [← hv, abs_mul] at hb
  norm_num at hb
  linarith

end BernsteinSim
```
