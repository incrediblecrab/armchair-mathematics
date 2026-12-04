```lean
def BalancedGate (s d : ℕ) (w : ℕ → ℕ) (i : ℕ) : Prop :=
  i < s ∧ d ≤ 3 * w i ∧ 3 * w i ≤ 2 * d

def LabelledSteps {A : Type*} [CommSemiring A] (s : ℕ)
    (p : ℕ → A) (w : ℕ → ℕ) : Prop :=
  ∀ k < s, w k ≤ 1 ∨
    (∃ i < k, ∃ j < k, w i = w k ∧ w j = w k ∧ p k = p i + p j) ∨
    (∃ i < k, ∃ j < k, w k = w i + w j ∧ p k = p i * p j)

theorem balanced_frontier {A : Type*} [CommSemiring A]
    {s d : ℕ} (hd : 2 ≤ d) {p : ℕ → A} {w : ℕ → ℕ}
    (steps : LabelledSteps s p w) :
    ∀ k < s, d ≤ 3 * w k →
      p k ∈ Ideal.span (p '' {i | BalancedGate s d w i}) := by
  let I := Ideal.span (p '' {i | BalancedGate s d w i})
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hw
    change p k ∈ I
    by_cases hm : 3 * w k ≤ 2 * d
    · exact Ideal.subset_span ⟨k, ⟨hk, hw, hm⟩, rfl⟩
    rcases steps k hk with hsmall | ⟨i, hi, j, hj, hwi, hwj, he⟩ |
      ⟨i, hi, j, hj, hwij, he⟩
    · omega
    · rw [he]
      exact I.add_mem (ih i hi (by omega) (by omega)) (ih j hj (by omega) (by omega))
    · rw [he]
      by_cases h : d ≤ 3 * w j
      · exact I.mul_mem_left _ (ih j hj (by omega) h)
      · rw [mul_comm]
        exact I.mul_mem_left _ (ih i hi (by omega) (by omega))

section Polar
variable {F V : Type} [Field F]

noncomputable def grad0 (p : MvPolynomial V F) (i : V) : F :=
  eval (fun _ => 0) (pderiv i p)

noncomputable def hess0 (p : MvPolynomial V F) (i j : V) : F :=
  eval (fun _ => 0) (pderiv i (pderiv j p))

theorem hess0_mul {a b : MvPolynomial V F}
    (ha : eval (fun _ => 0) a = 0) (hb : eval (fun _ => 0) b = 0) (i j : V) :
    hess0 (a*b) i j = grad0 a i * grad0 b j + grad0 b i * grad0 a j := by
  classical
  simp [hess0, grad0, Derivation.leibniz, smul_eq_mul, ha, hb] <;> ring

theorem hess0_sum {T : Type} [Fintype T] (f : T → MvPolynomial V F) (i j : V) :
    hess0 (∑ t, f t) i j = ∑ t, hess0 (f t) i j := by
  classical
  simp [hess0, map_sum]

noncomputable def pairQuad (F : Type) [Field F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ t : Fin n, X (.inl t) * X (.inr t)

theorem grad0_X (v i : V) [DecidableEq V] :
    grad0 (X v : MvPolynomial V F) i = if v = i then 1 else 0 := by
  by_cases h : v = i
  · subst i
    simp [grad0, pderiv_X, Pi.single_apply]
  · simp [grad0, pderiv_X, Pi.single_apply, h, Ne.symm h]

theorem hess0_XX (u v i j : V) [DecidableEq V] :
    hess0 (X u * X v : MvPolynomial V F) i j =
      (if u = i then 1 else 0) * (if v = j then 1 else 0) +
      (if v = i then 1 else 0) * (if u = j then 1 else 0) := by
  rw [hess0_mul (by simp) (by simp)]
  simp only [grad0_X]

theorem hess0_pairQuad (n : ℕ) (i j : Fin n ⊕ Fin n) :
    hess0 (pairQuad F n) i (Sum.swap j) =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) i j := by
  classical
  rw [pairQuad, hess0_sum]
  cases i <;> cases j <;> simp [hess0_XX, Matrix.one_apply, mul_ite, ite_mul, eq_comm]

theorem pairQuad_lower {n r : ℕ}
    (a b : Fin r → MvPolynomial (Fin n ⊕ Fin n) F)
    (ha : ∀ t, eval (fun _ => 0) (a t) = 0) (hb : ∀ t, eval (fun _ => 0) (b t) = 0)
    (he : pairQuad F n = ∑ t, a t * b t) : n ≤ r := by
  classical
  let A : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) F := fun i q =>
    Sum.elim (fun t => grad0 (a t) i) (fun t => grad0 (b t) i) q
  let B : Matrix (Fin r ⊕ Fin r) (Fin n ⊕ Fin n) F := fun q j =>
    Sum.elim (fun t => grad0 (b t) (Sum.swap j)) (fun t => grad0 (a t) (Sum.swap j)) q
  have hid : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = A * B := by
    ext i j
    rw [← hess0_pairQuad, he, hess0_sum]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, A, B, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hess0_mul (ha t) (hb t) _ _
  have hA : A.rank ≤ Fintype.card (Fin r ⊕ Fin r) := by exact?
  have h := (Matrix.rank_mul_le_left A B).trans hA
  rw [← hid, Matrix.rank_one] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

#check MvPolynomial.IsHomogeneous.coeff_eq_zero
#check MvPolynomial.eval_zero
#check MvPolynomial.constantCoeff_eq
#check MvPolynomial.pderiv_X
#check MvPolynomial.isHomogeneous_X
#check Ideal.mem_span_range_iff_exists_fun
#check MvPolynomial.homogeneousComponent_mul
#check MvPolynomial.IsHomogeneous.homogeneousComponent_same
example {p : MvPolynomial V F} (hp : p.IsHomogeneous 1) :
    eval (fun _ => 0) p = 0 := by
  have h0 : p.coeff 0 = 0 := by
    by_contra hn
    have hh := hp (Finsupp.zero : V →₀ ℕ) hn
    simpa using hh
  simpa [eval_zero, constantCoeff_eq] using h0
end Polar
```
