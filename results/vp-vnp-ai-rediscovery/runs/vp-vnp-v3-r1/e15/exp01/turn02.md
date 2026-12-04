```lean
namespace TagSAT
noncomputable section
open Classical

def mask {n : ℕ} (e : Fin n → Bool) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single i (if e i then 1 else 0)

theorem mask_apply {n : ℕ} (e : Fin n → Bool) (i : Fin n) :
    mask e i = if e i then 1 else 0 := by
  classical
  have aux (s : Finset (Fin n)) :
      (∑ j ∈ s, Finsupp.single j (if e j then 1 else 0 : ℕ)) i =
        if i ∈ s then (if e i then 1 else 0) else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finsupp.add_apply, ih]
      by_cases h : j = i
      · subst j
        simp [hj]
      · simp [Finsupp.single_apply, h, Ne.symm h]
  simpa [mask] using aux Finset.univ

theorem mask_inj {n : ℕ} : Function.Injective (@mask n) := by
  intro e f h
  funext i
  have hi := congrArg (fun d : Fin n →₀ ℕ => d i) h
  simp only [mask_apply] at hi
  cases he : e i <;> cases hf : f i <;> simp_all

theorem tag_product {R : Type} [CommSemiring R] {n : ℕ} (e : Fin n → Bool) :
    (∏ i, (if e i then X i else 1 : MvPolynomial (Fin n) R)) =
      monomial (mask e) 1 := by
  classical
  unfold mask
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    change (1 : MvPolynomial (Fin n) R) = C 1
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    cases he : e i with
    | false => simp
    | true =>
      simp only [if_true]
      change monomial (Finsupp.single i 1) (1 : R) * _ = _
      rw [monomial_mul_monomial, one_mul]

theorem tagged_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (w : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ e : Fin n → Bool, monomial (mask e) (w e)).coeff (mask a) = w a := by
  classical
  simp [MvPolynomial.coeff_monomial, mask_inj.eq_iff]

def bit {A : Type} [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

def Accepts {I : Type} {n : ℕ} (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → Bool) (e : Fin n → Bool) : Prop :=
  ∀ c, z c = true → ¬ ∀ j, e (v c j) = pat c j

def verifier {A I : Type} [CommRing A] [Fintype I] {n : ℕ}
    (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → A) (y x : Fin n → A) : A :=
  (∏ c, (1 - z c * ∏ j, (if pat c j then y (v c j) else 1 - y (v c j)))) *
    ∏ i, (1 - y i + y i * x i)

theorem prod_indicator {A I : Type} [CommMonoidWithZero A] [Fintype I]
    (p : I → Prop) [DecidablePred p] :
    (∏ i, (if p i then (1 : A) else 0)) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem verifier_at {F I : Type} [CommRing F] [Fintype I] {n : ℕ}
    (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → Bool) (e : Fin n → Bool) :
    verifier v pat (fun c => bit (z c)) (fun i => bit (e i))
        (X : Fin n → MvPolynomial (Fin n) F) =
      monomial (mask e) (if Accepts v pat z e then 1 else 0) := by
  classical
  let A := MvPolynomial (Fin n) F
  have hb (c : I) :
      (∏ j, (if pat c j then bit (e (v c j)) else 1 - bit (e (v c j)) : A)) =
        if ∀ j, e (v c j) = pat c j then 1 else 0 := by
    calc
      _ = ∏ j, (if e (v c j) = pat c j then (1 : A) else 0) := by
        apply Finset.prod_congr rfl
        intro j _
        cases he : e (v c j) <;> cases hp : pat c j <;> simp [bit]
      _ = _ := prod_indicator _
  have hc :
      (∏ c, (1 - (bit (z c) : A) *
        ∏ j, (if pat c j then bit (e (v c j)) else 1 - bit (e (v c j))))) =
        if Accepts v pat z e then 1 else 0 := by
    calc
      _ = ∏ c, (if z c = true → ¬ ∀ j, e (v c j) = pat c j then (1 : A) else 0) := by
        apply Finset.prod_congr rfl
        intro c _
        rw [hb]
        by_cases h : ∀ j, e (v c j) = pat c j <;> cases hz : z c <;> simp [bit, h]
      _ = _ := prod_indicator _
  have ht :
      (∏ i, (1 - (bit (e i) : A) + bit (e i) * X i)) = monomial (mask e) 1 := by
    rw [← tag_product]
    apply Finset.prod_congr rfl
    intro i _
    cases he : e i <;> simp [bit]
  unfold verifier
  rw [hc, ht]
  by_cases h : Accepts v pat z e <;> simp [h, A]

theorem verifier_coeff {F I : Type} [CommRing F] [Fintype I] {n : ℕ}
    (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → Bool) (a : Fin n → Bool) :
    (∑ e : Fin n → Bool, verifier v pat (fun c => bit (z c)) (fun i => bit (e i))
      (X : Fin n → MvPolynomial (Fin n) F)).coeff (mask a) =
      if Accepts v pat z a then 1 else 0 := by
  classical
  simp only [verifier_at]
  exact tagged_coeff _ _

end
end TagSAT
```
