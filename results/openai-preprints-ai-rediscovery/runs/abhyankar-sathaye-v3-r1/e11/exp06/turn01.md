```lean
open MvPolynomial

private inductive NewtonBound {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (b : ℤ) : MvPolynomial ι K → Prop
  | zero : NewtonBound w b 0
  | term (d : ι →₀ ℕ) (a : K) (h : w d ≤ b) : NewtonBound w b (monomial d a)
  | add {f g} : NewtonBound w b f → NewtonBound w b g → NewtonBound w b (f + g)

private theorem nb_support {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (b : ℤ) (f : MvPolynomial ι K)
    (h : ∀ d ∈ f.support, w d ≤ b) : NewtonBound w b f := by
  classical
  have build (s : Finset (ι →₀ ℕ)) (hs : ∀ d ∈ s, w d ≤ b) :
      NewtonBound w b (∑ d ∈ s, monomial d (f.coeff d)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact .add (.term _ _ (hs _ (Finset.mem_insert_self _ _)))
        (ih fun e he => hs _ (Finset.mem_insert_of_mem he))
  exact f.as_sum.symm ▸ build f.support h

private theorem nb_coeff {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {b : ℤ} {f : MvPolynomial ι K}
    (h : NewtonBound w b f) (d : ι →₀ ℕ) (hd : b < w d) : f.coeff d = 0 := by
  classical
  induction h with
  | zero => simp
  | term e a he =>
    have hn : e ≠ d := fun h => (not_lt_of_ge he) (h ▸ hd)
    simp [MvPolynomial.coeff_monomial, hn, Ne.symm hn]
  | add _ _ ih jh => simp [ih, jh]

private theorem nb_mono {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {a b : ℤ} {f : MvPolynomial ι K}
    (h : NewtonBound w a f) (hab : a ≤ b) : NewtonBound w b f := by
  induction h with
  | zero => exact .zero
  | term d c hd => exact .term _ _ (hd.trans hab)
  | add _ _ ih jh => exact .add ih jh

private theorem nb_mul {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {a b : ℤ} {f g : MvPolynomial ι K}
    (hf : NewtonBound w a f) (hg : NewtonBound w b g) : NewtonBound w (a+b) (f*g) := by
  induction hg with
  | zero => rw [mul_zero]; exact .zero
  | term d c hd =>
    induction hf with
    | zero => rw [zero_mul]; exact .zero
    | term e u he =>
      rw [MvPolynomial.monomial_mul]
      exact .term _ _ (by simpa only [map_add] using add_le_add he hd)
    | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | add _ _ ih jh => rw [mul_add]; exact .add ih jh

theorem newton_face_power_coeff {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (b : ℤ) (A G : MvPolynomial ι K)
    (ha : ∀ d ∈ A.support, w d ≤ b) (hg : ∀ d ∈ G.support, w d < b)
    (k : ℕ) (d : ι →₀ ℕ) (hd : k • b ≤ w d) :
    ((A+G)^k).coeff d = (A^k).coeff d := by
  have ba := nb_support w b A ha
  have bg := nb_support w (b-1) G (fun e he => by have := hg e he; omega)
  have bf := ba.add (nb_mono bg (by omega))
  have lift (j : ℕ) : NewtonBound w (j • b) (A^j) ∧
      ∃ L, NewtonBound w (j • b - 1) L ∧ (A+G)^j = A^j + L := by
    induction j with
    | zero =>
      refine ⟨?_, 0, .zero, by simp⟩
      simpa using (NewtonBound.term (w := w) (b := 0) (0 : ι →₀ ℕ) (1 : K) (by simp))
    | succ j ih =>
      obtain ⟨bh, L, bl, eq⟩ := ih
      rw [succ_nsmul, pow_succ A]
      refine ⟨nb_mul bh ba, A^j * G + L * (A+G), ?_, ?_⟩
      · apply NewtonBound.add
        · convert nb_mul bh bg using 1 <;> omega
        · convert nb_mul bl bf using 1 <;> omega
      · rw [pow_succ, eq]
        ring
  obtain ⟨_, L, bl, eq⟩ := lift k
  rw [eq, MvPolynomial.coeff_add, nb_coeff bl d (by omega), add_zero]

#check MvPolynomial.monomial_pow
#check add_pow
#check Nat.choose_mul_factorial_mul_factorial
#check Nat.Prime.not_dvd_factorial
#check MvPolynomial.coeff_monomial
#check Finsupp.linearCombination
#check Finsupp.lsum
```
