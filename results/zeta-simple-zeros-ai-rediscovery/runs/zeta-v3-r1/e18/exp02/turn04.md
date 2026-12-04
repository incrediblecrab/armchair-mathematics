```lean
namespace PrimeBlock

open Finset Polynomial

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R]

def selection (P A : Finset ι) (f g : ι → R) : R :=
  ∏ p ∈ P, if p ∈ A then g p else f p

theorem sum_selection (P : Finset ι) (f g : ι → R) :
    (∑ A ∈ P.powerset, selection P A f g) = ∏ p ∈ P, (f p + g p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [selection]
  | @insert p P hp ih =>
    have h₀ (A : Finset ι) (hA : A ∈ P.powerset) :
        selection (insert p P) A f g = f p * selection P A f g := by
      have h : p ∉ A := fun ha => hp (Finset.mem_powerset.mp hA ha)
      simp [selection, hp, h]
    have h₁ (A : Finset ι) :
        selection (insert p P) (insert p A) f g = g p * selection P A f g := by
      simp only [selection, Finset.prod_insert hp, Finset.mem_insert_self, if_true]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hqp : q ≠ p := fun he => hp (he ▸ hq)
      simp [hqp]
    have e₀ :
        (∑ A ∈ P.powerset, selection (insert p P) A f g) =
          f p * ∏ q ∈ P, (f q + g q) := by
      rw [← ih, Finset.mul_sum]
      exact Finset.sum_congr rfl h₀
    have e₁ :
        (∑ A ∈ P.powerset, selection (insert p P) (insert p A) f g) =
          g p * ∏ q ∈ P, (f q + g q) := by
      rw [← ih, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun A _ => h₁ A)
    rw [Finset.prod_insert hp, add_mul, Finset.sum_powerset_insert hp, e₀, e₁]

def localWeight (A B : Finset ι) (l r c : ι → R) (p : ι) : R :=
  if p ∈ B then (if p ∈ A then c p else r p) else (if p ∈ A then l p else 1)

def weight (P A B : Finset ι) (l r c : ι → R) : R :=
  ∏ p ∈ P, localWeight A B l r c p

theorem pair_expansion (P : Finset ι) (l r c : ι → R) :
    (∑ A ∈ P.powerset, ∑ B ∈ P.powerset, weight P A B l r c) =
    ∏ p ∈ P, (1 + l p + r p + c p) := by
  classical
  calc
    _ = ∑ A ∈ P.powerset, selection P A (fun p => 1 + r p) (fun p => l p + c p) := by
      apply Finset.sum_congr rfl
      intro A _
      calc
        _ = ∏ p ∈ P, ((if p ∈ A then l p else 1) + (if p ∈ A then c p else r p)) :=
          sum_selection P (fun p => if p ∈ A then l p else 1)
            (fun p => if p ∈ A then c p else r p)
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p _
          by_cases h : p ∈ A <;> simp [h]
    _ = _ := by
      rw [sum_selection]
      exact Finset.prod_congr rfl (fun p _ => by ring)

theorem marker (P A : Finset ι) (hA : A ⊆ P) (x : R) :
    (∏ p ∈ P, if p ∈ A then x else 1) = x ^ A.card := by
  classical
  have he : P.filter (fun p => p ∈ A) = A := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hA h, h⟩⟩
  rw [Finset.prod_ite]
  simp [he]

theorem marked (P : Finset ι) (l r c : ι → R) (x y : R) :
    (∑ A ∈ P.powerset, ∑ B ∈ P.powerset, weight P A B l r c * y^B.card * x^A.card) =
    ∏ p ∈ P, (1 + l p*x + r p*y + c p*y*x) := by
  classical
  rw [← pair_expansion P (fun p => l p*x) (fun p => r p*y) (fun p => c p*y*x)]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  unfold weight
  rw [← marker P B (Finset.mem_powerset.mp hB) y, ← marker P A (Finset.mem_powerset.mp hA) x,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [localWeight, ha, hb]

noncomputable section

def embed : R →+* Polynomial (Polynomial R) := Polynomial.C.comp Polynomial.C

def generator (P : Finset ι) (l r c : ι → R) : Polynomial (Polynomial R) :=
  ∏ p ∈ P, (1 + embed (l p)*X + embed (r p)*C X + embed (c p)*C X*X)

theorem polynomial_expansion (P : Finset ι) (l r c : ι → R) :
    generator P l r c =
    ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
      monomial A.card (monomial B.card (weight P A B l r c)) := by
  classical
  unfold generator
  rw [← marked P (fun p => embed (l p)) (fun p => embed (r p)) (fun p => embed (c p))
    (X : Polynomial (Polynomial R)) (C (X : Polynomial R))]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have hw : weight P A B (fun p => embed (l p)) (fun p => embed (r p))
      (fun p => embed (c p)) = embed (weight P A B l r c) := by
    unfold weight
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p _
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [localWeight, ha, hb]
  rw [hw]
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, embed, RingHom.comp_apply]

theorem coefficient (P : Finset ι) (l r c : ι → R) (i j : ℕ) :
    (((generator P l r c).coeff i).coeff j) =
    ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
      if A.card = i ∧ B.card = j then weight P A B l r c else 0 := by
  classical
  rw [polynomial_expansion]
  simp only [Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  by_cases hA : A.card = i <;> by_cases hB : B.card = j <;>
    simp [Polynomial.coeff_monomial, Finsupp.single_apply, hA, hB, Ne.symm, eq_comm]

theorem common_weight {p : ℂ} (hp : p ≠ 0) (α β : ℂ) :
    p ^ (1 + α + β) / (p ^ (1 + β) * p ^ (1 + α)) = 1 / p := by
  have e : (1 + β) + (1 + α) = (1 + α + β) + 1 := by ring
  have hn : p ^ (1 + α + β) ≠ 0 := by
    first | exact Complex.cpow_ne_zero hp _ | exact Complex.cpow_ne_zero hp | exact?
  rw [← Complex.cpow_add _ _ hp, e, Complex.cpow_add (1 + α + β) 1 hp, Complex.cpow_one]
  field_simp [hn, hp]

theorem cap_budget (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ)+2)/(2:ℝ)^j) = 6 - 2*((n:ℝ)+3)/(2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    field_simp <;> ring

end
end PrimeBlock
```
