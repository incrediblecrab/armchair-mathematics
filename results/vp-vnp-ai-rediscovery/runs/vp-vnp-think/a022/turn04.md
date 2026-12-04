```lean
namespace MiddlePadding

variable {V R : Type} [CommSemiring R]

/-- A decomposition of a degree-`3*m` form into products whose two degrees
both lie between `m` and `2*m`. -/
def Balanced (m : ℕ) (p : MvPolynomial V R) (ι : Type) [Fintype ι] : Prop :=
  ∃ (k : ι → ℕ) (a b : ι → MvPolynomial V R),
    (∀ i, m ≤ k i ∧ k i ≤ 2*m ∧
      (a i).IsHomogeneous (k i) ∧ (b i).IsHomogeneous (3*m - k i)) ∧
    p = ∑ i, a i * b i

/-- Homogeneity counting both the original variables and one fresh variable,
represented by the outer polynomial indeterminate. -/
def HomAt (D : ℕ) (q : Polynomial (MvPolynomial V R)) : Prop :=
  ∀ j, (q.coeff j).IsHomogeneous (D - j) ∧ (D < j → q.coeff j = 0)

/-- Equal-degree product decomposition of `Z^m * p`, with no restriction
on how either factor uses the fresh variable `Z`. -/
def Padded (m : ℕ) (p : MvPolynomial V R) (ι : Type) [Fintype ι] : Prop :=
  ∃ a b : ι → Polynomial (MvPolynomial V R),
    (∀ i, HomAt (2*m) (a i) ∧ HomAt (2*m) (b i)) ∧
    Polynomial.monomial m p = ∑ i, a i * b i

private theorem mono_hom {D j : ℕ} {a : MvPolynomial V R}
    (hj : j ≤ D) (ha : a.IsHomogeneous (D - j)) :
    HomAt D (Polynomial.monomial j a) := by
  intro t
  by_cases ht : t = j
  · subst t
    exact ⟨by simpa [Polynomial.coeff_monomial] using ha,
      fun h => (Nat.not_lt_of_ge hj h).elim⟩
  · have hz : (Polynomial.monomial j a).coeff t = 0 := by
      simp [Polynomial.coeff_monomial, ht, Ne.symm ht]
    exact ⟨by simpa only [hz] using isHomogeneous_zero V R (D - t), fun _ => hz⟩

private theorem anti_sum {M : Type} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    (∑ z ∈ Finset.HasAntidiagonal.antidiagonal m, g z) =
      ∑ j : Fin (m+1), g (j.val, m - j.val) := by
  classical
  have deg {z : ℕ × ℕ} (hz : z ∈ Finset.HasAntidiagonal.antidiagonal m) :
      z.1 + z.2 = m := by simpa using hz
  let ix (z : ℕ × ℕ) (hz : z ∈ Finset.HasAntidiagonal.antidiagonal m) : Fin (m+1) :=
    ⟨z.1, by have h := deg hz; omega⟩
  apply Finset.sum_bij ix
  · intro z hz
    exact Finset.mem_univ _
  · intro z hz t ht he
    have hfst : z.1 = t.1 := congrArg (fun j : Fin (m+1) => j.val) he
    have h₁ := deg hz
    have h₂ := deg ht
    exact Prod.ext hfst (by omega)
  · intro t _
    have ht := t.isLt
    have hd : t.val + (m - t.val) = m := by omega
    have hz : (t.val, m - t.val) ∈ Finset.HasAntidiagonal.antidiagonal m := by
      simpa using hd
    exact ⟨_, hz, Fin.ext rfl⟩
  · intro z hz
    have hd := deg hz
    change g z = g (z.1, m - z.1)
    apply congrArg g
    exact Prod.ext rfl (by dsimp; omega)

/-- Padding turns the middle-degree circuit cut into an equal-degree product
rank problem without increasing its number of products. Conversely, extracting
the padding coefficient costs at most `m+1` balanced products per product. -/
theorem compare_ranks (m : ℕ) (p : MvPolynomial V R) (ι : Type) [Fintype ι] :
    (Balanced m p ι → Padded m p ι) ∧
    (Padded m p ι → Balanced m p (ι × Fin (m+1))) := by
  classical
  constructor
  · rintro ⟨k, a, b, hab, he⟩
    refine ⟨fun i => Polynomial.monomial (2*m - k i) (a i),
      fun i => Polynomial.monomial (k i - m) (b i), ?_, ?_⟩
    · intro i
      obtain ⟨hlo, hhi, ha, hb⟩ := hab i
      constructor
      · apply mono_hom
        · omega
        · rwa [show 2*m - (2*m - k i) = k i by omega]
      · apply mono_hom
        · omega
        · rwa [show 2*m - (k i - m) = 3*m - k i by omega]
    · calc
        Polynomial.monomial m p = ∑ i, Polynomial.monomial m (a i * b i) := by
          rw [he]
          first
          | exact map_sum (Polynomial.monomial m) _ _
          | classical
            have aux (s : Finset ι) :
                Polynomial.monomial m (∑ i ∈ s, a i * b i) =
                  ∑ i ∈ s, Polynomial.monomial m (a i * b i) := by
              induction s using Finset.induction_on with
              | empty => simp
              | insert i s hi ih => simp [hi, Polynomial.monomial_add, ih]
            exact aux _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          obtain ⟨hlo, hhi, _, _⟩ := hab i
          have hd : 2*m - k i + (k i - m) = m := by omega
          change Polynomial.monomial m (a i * b i) =
            Polynomial.monomial (2*m - k i) (a i) * Polynomial.monomial (k i - m) (b i)
          rw [Polynomial.monomial_mul_monomial, hd]
  · rintro ⟨a, b, hab, he⟩
    refine ⟨fun t => 2*m - t.2.val,
      fun t => (a t.1).coeff t.2.val, fun t => (b t.1).coeff (m - t.2.val), ?_, ?_⟩
    · rintro ⟨i, t⟩
      have ht := t.isLt
      change m ≤ 2*m - t.val ∧ 2*m - t.val ≤ 2*m ∧
        ((a i).coeff t.val).IsHomogeneous (2*m - t.val) ∧
        ((b i).coeff (m - t.val)).IsHomogeneous (3*m - (2*m - t.val))
      refine ⟨by omega, by omega, ((hab i).1 t.val).1, ?_⟩
      rw [show 3*m - (2*m - t.val) = 2*m - (m - t.val) by omega]
      exact ((hab i).2 (m - t.val)).1
    · have sumCoeff (s : Finset ι) :
          (∑ i ∈ s, a i * b i).coeff m = ∑ i ∈ s, (a i * b i).coeff m := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]
      calc
        p = (Polynomial.monomial m p).coeff m := by simp [Polynomial.coeff_monomial]
        _ = (∑ i, a i * b i).coeff m :=
          congrArg (fun q : Polynomial (MvPolynomial V R) => q.coeff m) he
        _ = ∑ i, (a i * b i).coeff m := sumCoeff Finset.univ
        _ = ∑ i, ∑ j : Fin (m+1), (a i).coeff j.val * (b i).coeff (m - j.val) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.coeff_mul]
          exact anti_sum m (fun z => (a i).coeff z.1 * (b i).coeff z.2)
        _ = _ := by simp only [Fintype.sum_prod_type]

end MiddlePadding
```
