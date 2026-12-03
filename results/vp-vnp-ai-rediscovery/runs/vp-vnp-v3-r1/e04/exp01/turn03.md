```lean
namespace UniversalVerifier

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def newLayer {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ) : A :=
  (if k = 0 then ∑ v, w.input t v * x v else 0) +
    (∑ i ∈ Finset.range t, w.lin t i * H i k) +
    ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
      w.quad t i j * ∑ a ∈ Finset.range k, H i a * H j (k - 1 - a)

def history {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) : ℕ → (ℕ → ℕ → A)
  | 0 => fun _ _ => 0
  | t + 1 => fun i k =>
      if i = t then newLayer w x t (history w x t) k else history w x t i k

theorem coeff_mul_endpoints {A : Type} [CommSemiring A]
    (p q : Polynomial A) (k : ℕ) :
    (p * q).coeff (k + 1) =
      p.coeff 0 * q.coeff (k + 1) + q.coeff 0 * p.coeff (k + 1) +
        ∑ a ∈ Finset.range k, p.coeff (a + 1) * q.coeff (k - 1 - a + 1) := by
  have hc (n : ℕ) : (p * q).coeff n =
      ∑ a ∈ Finset.range (n + 1), p.coeff a * q.coeff (n - a) := by
    rw [Polynomial.coeff_mul]
    apply Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
  let f (a : ℕ) := p.coeff a * q.coeff (k + 1 - a)
  have hm : (∑ a ∈ Finset.range k, f (a + 1)) =
      ∑ a ∈ Finset.range k, p.coeff (a + 1) * q.coeff (k - 1 - a + 1) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hak := Finset.mem_range.mp ha
    have he : k + 1 - (a + 1) = k - 1 - a + 1 := by omega
    simp only [f, he]
  rw [hc]
  change (∑ a ∈ Finset.range (k + 1 + 1), f a) = _
  rw [Finset.sum_range_succ f (k + 1), Finset.sum_range_succ' f k, hm]
  simp only [f, Nat.sub_zero, Nat.sub_self]
  ac_rfl

noncomputable def scaleInputs {I R : Type} [CommSemiring R] :
    MvPolynomial I R →+* Polynomial (MvPolynomial I R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)

@[simp] theorem scaleInputs_C {I R : Type} [CommSemiring R] (a : R) :
    scaleInputs (MvPolynomial.C a : MvPolynomial I R) =
      Polynomial.C (MvPolynomial.C a) := by simp [scaleInputs]

@[simp] theorem scaleInputs_X {I R : Type} [CommSemiring R] (i : I) :
    scaleInputs (MvPolynomial.X i : MvPolynomial I R) =
      Polynomial.C (MvPolynomial.X i) * Polynomial.X := by simp [scaleInputs]

theorem scaleInputs_coeff_zero {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).coeff 0 = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [Polynomial.mul_coeff_zero]

theorem scaled_product_gate {I R : Type} [CommSemiring R]
    (p q : MvPolynomial I R) (k : ℕ) :
    (scaleInputs (p * q)).coeff (k + 1) =
      MvPolynomial.C (MvPolynomial.constantCoeff q) * (scaleInputs p).coeff (k + 1) +
      MvPolynomial.C (MvPolynomial.constantCoeff p) * (scaleInputs q).coeff (k + 1) +
        ∑ a ∈ Finset.range k,
          (scaleInputs p).coeff (a + 1) * (scaleInputs q).coeff (k - 1 - a + 1) := by
  rw [map_mul, coeff_mul_endpoints, scaleInputs_coeff_zero, scaleInputs_coeff_zero]
  ac_rfl

inductive Shape (I : Type) (t : ℕ) where
  | var (v : I)
  | scalar
  | plus (i j : Fin t)
  | times (i j : Fin t)

def Shape.OK {I R : Type} [CommSemiring R] {t : ℕ}
    (d : Shape I t) (l : ℕ → MvPolynomial I R) : Prop :=
  match d with
  | .var v => l t = X v
  | .scalar => ∃ a, l t = C a
  | .plus i j => l t = l i + l j
  | .times i j => l t = l i * l j

theorem shapes_of_computes {I R : Type} [CommSemiring R] {p : MvPolynomial I R}
    {s : ℕ} (hp : Computes p s) :
    ∃ (l : ℕ → MvPolynomial I R) (g : (t : ℕ) → Shape I t) (o : Fin s),
      l o = p ∧ ∀ t < s, (g t).OK l := by
  classical
  obtain ⟨l, hl, o, ho, he⟩ := hp
  have hex (t : ℕ) : ∃ d : Shape I t, t < s → d.OK l := by
    by_cases ht : t < s
    · rcases hl t ht with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨.var v, fun _ => h⟩
      · exact ⟨.scalar, fun _ => ⟨a, h⟩⟩
      · exact ⟨.plus ⟨i, hi⟩ ⟨j, hj⟩, fun _ => h⟩
      · exact ⟨.times ⟨i, hi⟩ ⟨j, hj⟩, fun _ => h⟩
    · exact ⟨.scalar, fun h => (ht h).elim⟩
  exact ⟨l, fun t => (hex t).choose, ⟨o, ho⟩, he, fun t => (hex t).choose_spec⟩

noncomputable def shapeWeights {I A : Type} [CommSemiring A]
    (g : (t : ℕ) → Shape I t) (c : ℕ → A) : Weights I A := by
  classical
  exact {
    bias := c
    input := fun t u => match g t with
      | .var v => if u = v then 1 else 0
      | _ => 0
    lin := fun t h => match g t with
      | .plus i j =>
        (if h = i.val then 1 else 0) + (if h = j.val then 1 else 0)
      | .times i j =>
        (if h = i.val then c j else 0) + (if h = j.val then c i else 0)
      | _ => 0
    quad := fun t h z => match g t with
      | .times i j => if h = i.val then (if z = j.val then 1 else 0) else 0
      | _ => 0 }

theorem layer_specializes {I R : Type} [Fintype I] [CommSemiring R]
    (l : ℕ → MvPolynomial I R) (g : (t : ℕ) → Shape I t)
    (t k : ℕ) (ok : (g t).OK l) (H : ℕ → ℕ → MvPolynomial I R)
    (hH : ∀ i : Fin t, ∀ a, H i a = (scaleInputs (l i)).coeff (a + 1)) :
    newLayer (shapeWeights g (fun u => C (constantCoeff (l u)))) X t H k =
      (scaleInputs (l t)).coeff (k + 1) := by
  classical
  cases h : g t with
  | var v =>
    rw [h] at ok
    change l t = X v at ok
    rw [ok]
    by_cases hk : k = 0 <;>
      simp [newLayer, shapeWeights, h, ite_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C, hk, Ne.symm, Finset.sum_ite_eq']
  | scalar =>
    rw [h] at ok
    obtain ⟨a, ha⟩ := ok
    rw [ha]
    simp [newLayer, shapeWeights, h, Polynomial.coeff_C]
  | plus i j =>
    rw [h] at ok
    change l t = l i + l j at ok
    rw [ok, map_add, Polynomial.coeff_add]
    simp [newLayer, shapeWeights, h, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', i.isLt, j.isLt, hH]
  | times i j =>
    rw [h] at ok
    change l t = l i * l j at ok
    rw [ok, scaled_product_gate]
    simp [newLayer, shapeWeights, h, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', i.isLt, j.isLt, hH]

theorem specialized_history {I R : Type} [Fintype I] [CommSemiring R]
    (l : ℕ → MvPolynomial I R) (g : (t : ℕ) → Shape I t)
    (s : ℕ) (hg : ∀ t < s, (g t).OK l) (t : ℕ) (ht : t ≤ s) (i : ℕ) (hi : i < t) (k : ℕ) :
    history (shapeWeights g (fun u => C (constantCoeff (l u)))) X t i k =
      (scaleInputs (l i)).coeff (k + 1) := by
  induction t generalizing i k with
  | zero => omega
  | succ t ih =>
    by_cases he : i = t
    · subst i
      simp only [history, if_pos rfl]
      apply layer_specializes l g t k (hg t (by omega))
      intro j a
      exact ih (by omega) j j.isLt a
    · simp only [history, if_neg he]
      exact ih (by omega) i (by omega) k

end UniversalVerifier
```
