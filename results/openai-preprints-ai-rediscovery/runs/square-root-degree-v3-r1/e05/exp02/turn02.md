```lean
namespace Biased14

open QuarticSV Polynomial

abbrev I := Fin 14
abbrev ZP := Polynomial ℤ

noncomputable def wt (x : Cube I) : ZP :=
  ∏ i, if x i then X else 1

theorem wt_nonneg (x : Cube I) (k : ℕ) : 0 ≤ (wt x).coeff k := by
  classical
  simp [wt, Finset.prod_ite, coeff_X_pow]

theorem wal_gen (s : Finset I) :
    ∑ x : Cube I, C (wal s x) * wt x =
      (1-X : ZP)^s.card * (1+X : ZP)^(14-s.card) := by
  classical
  have one (i : I) : (∑ b : Bool, (C (bitWeight s i b) : ZP) *
      (if b then X else 1)) = if i ∈ s then 1-X else 1+X := by
    by_cases h : i ∈ s <;> simp [h, Fintype.sum_bool, bitWeight] <;> ring
  calc
    _ = ∑ x : Cube I, ∏ i, ((C (bitWeight s i (x i)) : ZP) *
          (if x i then X else 1)) := by
      simp only [wal, wt, map_prod, Finset.prod_mul_distrib]
    _ = ∏ i : I, ∑ b : Bool, ((C (bitWeight s i b) : ZP) *
          (if b then X else 1)) := by rw [Fintype.prod_sum]
    _ = _ := by
      simp [one, Finset.prod_ite, Finset.card_compl]

theorem synth_gen (a : Finset I → ℤ) :
    ∑ x : Cube I, C (synth a x) * wt x =
      ∑ s, C (a s) * ((1-X : ZP)^s.card * (1+X : ZP)^(14-s.card)) := by
  classical
  simp only [synth, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, wal_gen]

end Biased14
```
