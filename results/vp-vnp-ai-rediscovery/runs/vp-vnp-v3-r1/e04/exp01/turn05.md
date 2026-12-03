```lean
namespace UniversalVerifier

theorem polyCoeff_sum {I A : Type} [CommSemiring A] (s : Finset I)
    (f : I → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp [hj, Polynomial.coeff_add, ih]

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

theorem scaleInputs_eval_one {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [Polynomial.eval_add, hp, hq]
  | mul_X p v hp => simp [Polynomial.eval_mul, hp]

theorem scaleInputs_coeff_zero {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).coeff 0 = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [Polynomial.mul_coeff_zero]

theorem scaleInputs_monomial {I R : Type} [CommSemiring R] (d : I →₀ ℕ) (a : R) :
    scaleInputs (monomial d a) =
      Polynomial.C (monomial d a) * Polynomial.X ^ d.sum (fun _ n => n) := by
  classical
  rw [scaleInputs, MvPolynomial.eval₂Hom_monomial]
  change Polynomial.C (C a) *
      (∏ i ∈ d.support, (Polynomial.C (X i) * Polynomial.X) ^ d i) =
    Polynomial.C (monomial d a) * Polynomial.X ^ (∑ i ∈ d.support, d i)
  rw [MvPolynomial.monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum, mul_assoc]

theorem scaleInputs_high_coeff {I R : Type} [CommSemiring R] (p : MvPolynomial I R)
    {k : ℕ} (hk : p.totalDegree < k) : (scaleInputs p).coeff k = 0 := by
  classical
  calc
    _ = (scaleInputs (∑ d ∈ p.support, monomial d (p.coeff d))).coeff k :=
      congrArg (fun q : MvPolynomial I R => (scaleInputs q).coeff k) p.as_sum
    _ = 0 := by
      rw [map_sum, polyCoeff_sum]
      apply Finset.sum_eq_zero
      intro d hd
      have hne : d.sum (fun _ n => n) ≠ k := ne_of_lt ((le_totalDegree hd).trans_lt hk)
      simp [scaleInputs_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, hne, Ne.symm hne]

theorem reconstruct {I R : Type} [CommSemiring R] (p : MvPolynomial I R)
    (m : ℕ) (hd : p.totalDegree ≤ m) :
    C (constantCoeff p) + ∑ k ∈ Finset.range m, (scaleInputs p).coeff (k + 1) = p := by
  classical
  have he : (∑ j ∈ Finset.range (m + 1),
      Polynomial.monomial j ((scaleInputs p).coeff j)) = scaleInputs p := by
    apply Polynomial.ext
    intro k
    rw [polyCoeff_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k < m + 1
    · simp [Finset.sum_ite_eq, Finset.sum_ite_eq', hk]
    · have hz := scaleInputs_high_coeff p (k := k) (by omega)
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq', hk, hz]
  let φ := Polynomial.evalRingHom (1 : MvPolynomial I R)
  calc
    _ = ∑ j ∈ Finset.range (m + 1), (scaleInputs p).coeff j := by
      rw [Finset.sum_range_succ', scaleInputs_coeff_zero, add_comm]
    _ = φ (∑ j ∈ Finset.range (m + 1),
        Polynomial.monomial j ((scaleInputs p).coeff j)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = (Polynomial.monomial j ((scaleInputs p).coeff j)).eval 1
      simp [Polynomial.eval_monomial]
    _ = p := by rw [he]; exact scaleInputs_eval_one p

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def Weights.transport {I A B : Type} (w : Weights I A) (φ : A → B) : Weights I B where
  bias t := φ (w.bias t)
  input t v := φ (w.input t v)
  lin t i := φ (w.lin t i)
  quad t i j := φ (w.quad t i j)

inductive Shape (I : Type) (t : ℕ) where
  | var (v : I)
  | scalar
  | plus (i j : Fin t)
  | times (i j : Fin t)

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

theorem shapeWeights_transport {I A B : Type} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (g : (t : ℕ) → Shape I t) (c : ℕ → A) :
    (shapeWeights g c).transport φ = shapeWeights g (fun t => φ (c t)) := by
  classical
  unfold Weights.transport shapeWeights
  congr 1
  · funext t u
    cases g t <;> dsimp only <;> split_ifs <;> simp
  · funext t h
    cases g t <;> dsimp only <;> split_ifs <;> simp
  · funext t h z
    cases g t <;> dsimp only <;> split_ifs <;> simp

noncomputable def extendBits {J K : Type} (ι : J ↪ K) (b : J → Bool) (k : K) : Bool := by
  classical
  exact if h : ∃ j, ι j = k then b h.choose else false

@[simp] theorem extendBits_at {J K : Type} (ι : J ↪ K) (b : J → Bool) (j : J) :
    extendBits ι b (ι j) = b j := by
  classical
  have h : ∃ i, ι i = ι j := ⟨j, rfl⟩
  simp only [extendBits, dif_pos h]
  rw [ι.injective h.choose_spec]

theorem extendBits_characterization {J K : Type} (ι : J ↪ K) (e : K → Bool) (b : J → Bool) :
    e = extendBits ι b ↔ (∀ k, k ∉ Set.range ι → e k = false) ∧ (fun j => e (ι j)) = b := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun k hk => ?_, funext (extendBits_at ι b)⟩
    exact dif_neg hk
  · rintro ⟨hpad, rfl⟩
    funext k
    by_cases hk : k ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hk
      simp
    · exact (hpad k hk).trans (dif_neg hk).symm

theorem masked_padding_sum {J K A : Type} [Fintype J] [Fintype K] [CommRing A]
    (ι : J ↪ K) (f : (J → Bool) → A) :
    (∑ e : K → Bool, (∏ k : K, 1 -
      (if k ∈ Set.range ι then (0 : A) else 1) * (if e k then 1 else 0)) *
      f (fun j => e (ι j))) = ∑ b : J → Bool, f b := by
  classical
  calc
    _ = ∑ e : K → Bool, ∑ b : J → Bool, if e = extendBits ι b then f b else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases good : ∀ k, k ∉ Set.range ι → e k = false
      · have hm : (∏ k : K, 1 - (if k ∈ Set.range ι then (0 : A) else 1) *
            (if e k then 1 else 0)) = 1 := by
          apply Finset.prod_eq_one
          intro k _
          by_cases h : k ∈ Set.range ι
          · simp [h]
          · simp [h, good k h]
        simp [hm, extendBits_characterization, good, Finset.sum_ite_eq]
      · obtain ⟨k, hk, hke⟩ : ∃ k, k ∉ Set.range ι ∧ e k ≠ false := by
          simpa only [not_forall, Classical.not_imp] using good
        have hkt : e k = true := by cases h : e k <;> simp_all
        have hm : (∏ j : K, 1 - (if j ∈ Set.range ι then (0 : A) else 1) *
            (if e j then 1 else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hkt])
        simp [hm, extendBits_characterization, good]
    _ = ∑ b : J → Bool, ∑ e : K → Bool, if e = extendBits ι b then f b else 0 :=
      Finset.sum_comm
    _ = _ := by simp [Finset.sum_ite_eq']

end UniversalVerifier
```
