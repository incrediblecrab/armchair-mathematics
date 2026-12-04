```lean
namespace BudgetQE

-- After elimination, move each closed ring equality to the form z = 0.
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
  | atom z =>
    change (z : R) = 0 ↔ p ∣ z.natAbs
    cases z with
    | ofNat n => simpa using CharP.cast_eq_zero_iff R p n
    | negSucc n =>
      simpa [Int.cast_negSucc, Nat.cast_succ] using CharP.cast_eq_zero_iff R p (n + 1)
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

-- q m is the eliminated test for success at budget m with the exponent fixed.
theorem finite_prime_patch_iff (q : ℕ → ClosedTest) :
    ((∃ m, ¬ inChar 0 (q m)) ∧
      ∀ p : ℕ, p.Prime → ∃ m, ¬ inChar p (q m)) ↔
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

end BudgetQE
```
