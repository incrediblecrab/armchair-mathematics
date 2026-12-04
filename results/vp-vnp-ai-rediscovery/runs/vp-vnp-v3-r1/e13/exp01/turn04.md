```lean
namespace BudgetQE

theorem intCast_eq_zero_iff_abs {R : Type} [Ring R] (p : ℕ) [CharP R p] (z : ℤ) :
    (z : R) = 0 ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat n => simpa using CharP.cast_eq_zero_iff R p n
  | negSucc n =>
    calc
      ((Int.negSucc n : ℤ) : R) = 0 ↔ -((n : R) + 1) = 0 := by
        rw [Int.cast_negSucc, Nat.cast_succ]
      _ ↔ ((n : R) + 1) = 0 := neg_eq_zero
      _ ↔ p ∣ (Int.negSucc n).natAbs := by
        simpa [Nat.cast_succ] using CharP.cast_eq_zero_iff R p (n + 1)

inductive ClosedTest where
  | atom (z : ℤ)
  | neg (t : ClosedTest)
  | conj (t u : ClosedTest)

def ClosedTest.interp (a : ℤ → Prop) : ClosedTest → Prop
  | .atom z => a z
  | .neg t => ¬ t.interp a
  | .conj t u => t.interp a ∧ u.interp a

def inChar (p : ℕ) (t : ClosedTest) : Prop :=
  t.interp (fun z => p ∣ z.natAbs)

theorem interp_iff_inChar (R : Type) [Ring R] (p : ℕ) [CharP R p] (t : ClosedTest) :
    t.interp (fun z => (z : R) = 0) ↔ inChar p t := by
  induction t with
  | atom z => exact intCast_eq_zero_iff_abs p z
  | neg t ih => exact not_congr ih
  | conj t u ht hu => exact and_congr ht hu

def exceptionsProduct : ClosedTest → ℕ
  | .atom z => if z.natAbs = 0 then 1 else z.natAbs
  | .neg t => exceptionsProduct t
  | .conj t u => exceptionsProduct t * exceptionsProduct u

theorem exceptionsProduct_ne_zero (t : ClosedTest) : exceptionsProduct t ≠ 0 := by
  induction t with
  | atom z => by_cases h : z.natAbs = 0 <;> simp [exceptionsProduct, h]
  | neg t ih => exact ih
  | conj t u ht hu => exact Nat.mul_ne_zero ht hu

theorem agrees_off_product (p : ℕ) (t : ClosedTest) :
    (¬ p ∣ exceptionsProduct t) → (inChar p t ↔ inChar 0 t) := by
  induction t with
  | atom z =>
    intro h
    change (p ∣ z.natAbs) ↔ (0 ∣ z.natAbs)
    by_cases hz : z.natAbs = 0
    · simp [hz]
    · have hn : ¬ p ∣ z.natAbs := by simpa [exceptionsProduct, hz] using h
      simp [hz, hn]
  | neg t ih => exact fun h => not_congr (ih h)
  | conj t u ht hu =>
    intro h
    exact and_congr (ht (fun hd => h (dvd_mul_of_dvd_left hd _)))
      (hu (fun hd => h (dvd_mul_of_dvd_right hd _)))

theorem finite_prime_patch_iff (q : ℕ → ClosedTest) :
    ((∃ m, ¬ inChar 0 (q m)) ∧ ∀ p : ℕ, p.Prime → ∃ m, ¬ inChar p (q m)) ↔
    ∃ m₀ B : ℕ, ¬ inChar 0 (q m₀) ∧
      ∀ p ∈ (exceptionsProduct (q m₀)).primeFactors, ∃ m ≤ B, ¬ inChar p (q m) := by
  classical
  constructor
  · rintro ⟨⟨m₀, h₀⟩, hp⟩
    let T := (exceptionsProduct (q m₀)).primeFactors
    have hex (p : ↥T) : ∃ m, ¬ inChar p.val (q m) :=
      hp p.val (Nat.prime_of_mem_primeFactors p.property)
    choose w hw using hex
    refine ⟨m₀, Finset.univ.sup w, h₀, ?_⟩
    intro p hmem
    let i : ↥T := ⟨p, hmem⟩
    exact ⟨w i, Finset.le_sup (f := w) (Finset.mem_univ i), hw i⟩
  · rintro ⟨m₀, B, h₀, patches⟩
    refine ⟨⟨m₀, h₀⟩, ?_⟩
    intro p hp
    by_cases hd : p ∣ exceptionsProduct (q m₀)
    · have hmem : p ∈ (exceptionsProduct (q m₀)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hd, exceptionsProduct_ne_zero _⟩
      obtain ⟨m, _, hm⟩ := patches p hmem
      exact ⟨m, hm⟩
    · exact ⟨m₀, fun hm => h₀ ((agrees_off_product p (q m₀) hd).mp hm)⟩

theorem coeff_map_at {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) (p : MvPolynomial V A) (d : V →₀ ℕ) :
    (MvPolynomial.map u p).coeff d = u (p.coeff d) := by
  exact?

theorem specialized_eq_iff {V F A B : Type} [DecidableEq V]
    [CommSemiring A] [CommSemiring B] [CommSemiring F] (u : A →+* F) (v : B →+* F)
    (p : MvPolynomial V A) (q : MvPolynomial V B) :
    MvPolynomial.map u p = MvPolynomial.map v q ↔
      ∀ d ∈ p.support ∪ q.support, u (p.coeff d) = v (q.coeff d) := by
  classical
  constructor
  · intro h d _
    simpa only [coeff_map_at] using congrArg (fun t : MvPolynomial V F => t.coeff d) h
  · intro h
    ext d
    rw [coeff_map_at, coeff_map_at]
    by_cases hd : d ∈ p.support ∪ q.support
    · exact h d hd
    · have hp : d ∉ p.support := fun hc => hd (Finset.mem_union_left _ hc)
      have hq : d ∉ q.support := fun hc => hd (Finset.mem_union_right _ hc)
      rw [MvPolynomial.notMem_support_iff.mp hp, MvPolynomial.notMem_support_iff.mp hq,
        map_zero, map_zero]

theorem specialized_degree_iff {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) (p : MvPolynomial V A) (m : ℕ) :
    (MvPolynomial.map u p).totalDegree ≤ m ↔
      ∀ d ∈ p.support, m < d.sum (fun _ n => n) → u (p.coeff d) = 0 := by
  classical
  constructor
  · intro h d _ hhi
    by_contra hn
    have hd : d ∈ (MvPolynomial.map u p).support :=
      MvPolynomial.mem_support_iff.mpr (by rwa [coeff_map_at])
    exact (Nat.not_le_of_lt hhi) ((MvPolynomial.le_totalDegree hd).trans h)
  · intro h
    apply Finset.sup_le
    intro d hd
    by_contra! hhi
    have hn := MvPolynomial.mem_support_iff.mp hd
    rw [coeff_map_at] at hn
    have horig : d ∈ p.support := MvPolynomial.mem_support_iff.mpr (fun hz => by
      simp [hz] at hn)
    exact hn (h d horig hhi)

noncomputable def bitSum {V A : Type} [CommSemiring A] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) A) : MvPolynomial V A :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem map_bitSum {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) A) :
    MvPolynomial.map u (bitSum p) = bitSum (MvPolynomial.map u p) := by
  classical
  unfold bitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
    cases i with
    | inl v => simp
    | inr j => cases he : e j <;> simp [he]

end BudgetQE
```
