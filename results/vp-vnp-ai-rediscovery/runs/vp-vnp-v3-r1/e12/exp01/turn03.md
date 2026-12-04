```lean
namespace Ascent
noncomputable section

inductive Op (V L : Type) (t : ℕ) where
  | var (v : V)
  | lit (c : L)
  | add (i j : Fin t)
  | mul (i j : Fin t)

def Op.denote {V L : Type} [Field L] {t : ℕ}
    (q : ℕ → MvPolynomial V L) : Op V L t → MvPolynomial V L
  | .var v => X v
  | .lit c => C c
  | .add i j => q i + q j
  | .mul i j => q i * q j

variable {V W K L : Type} [Field K]

def row {t : ℕ} (z : W) (x : V → W) (o : Op V L t)
    (u : Fin t → ℕ → MvPolynomial W K) : ℕ → MvPolynomial W K
  | 0 => X z
  | j+1 => match o with
    | .var v => if j = 0 then X (x v) else 0
    | .lit _ => 0
    | .add i k => u i (j+1) + u k (j+1)
    | .mul i k => ∑ a ∈ Finset.range (j+2), u i a * u k (j+1-a)

def piece (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t : ℕ) : ℕ → MvPolynomial W K :=
  row (z t) x (op t) (fun i => piece z x op i.val)
termination_by t
decreasing_by exact i.isLt

theorem degree_sum_le {ι : Type} (S : Finset ι) (f : ι → MvPolynomial W K)
    (B : ℕ) (h : ∀ a ∈ S, (f a).totalDegree ≤ B) :
    (∑ a ∈ S, f a).totalDegree ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le
      (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem split_bound {a b j i k t : ℕ} (hab : a+b = j)
    (hj : 0 < j) (hi : i < t) (hk : k < t) :
    max 1 (a*(i+1)) + max 1 (b*(k+1)) ≤ j*(t+1) := by
  have h₁ := Nat.mul_le_mul_left a (show i+1 ≤ t by omega)
  have h₂ := Nat.mul_le_mul_left b (show k+1 ≤ t by omega)
  have h₃ : 2 ≤ j*(t+1) := calc
    2 = 1*2 := rfl
    _ ≤ _ := Nat.mul_le_mul hj (by omega)
  have h₄ : j*(t+1) = a*t + b*t + j := by
    rw [Nat.mul_add, Nat.mul_one, ← hab, Nat.add_mul]
  simp only [max_def]
  split_ifs <;> omega

theorem piece_degree (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t j : ℕ) :
    (piece (K := K) z x op t j).totalDegree ≤ max 1 (j*(t+1)) := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    rw [piece]
    cases j with
    | zero => simp [row]
    | succ j =>
      have hb (i : Fin t) :
          max 1 ((j+1)*(i.val+1)) ≤ max 1 ((j+1)*(t+1)) :=
        max_le_max_left _ (Nat.mul_le_mul_left _ (by have := i.isLt; omega))
      cases ho : op t with
      | var v =>
        by_cases hj : j = 0 <;> simp [row, hj]
      | lit c => simp [row]
      | add i k =>
        exact (totalDegree_add _ _).trans (max_le
          ((ih i i.isLt _).trans (hb i)) ((ih k k.isLt _).trans (hb k)))
      | mul i k =>
        apply degree_sum_le
        intro a ha
        have ha' := Finset.mem_range.mp ha
        exact (totalDegree_mul _ _).trans <| (Nat.add_le_add
          (ih i i.isLt _) (ih k k.isLt _)).trans <|
          (split_bound (show a+(j+1-a) = j+1 by omega)
            (by omega) i.isLt k.isLt).trans (le_max_right _ _)

variable [Field L]

def stretch : MvPolynomial V L →+* Polynomial (MvPolynomial V L) :=
  eval₂Hom (Polynomial.C.comp (MvPolynomial.C : L →+* MvPolynomial V L))
    (fun v => Polynomial.C (X v) * Polynomial.X)

theorem stretch_coeff_zero (p : MvPolynomial V L) :
    (stretch p).coeff 0 = C (constantCoeff p) := by
  have h : Polynomial.constantCoeff.comp (stretch (V := V) (L := L)) =
      MvPolynomial.C.comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem stretch_eval_one (p : MvPolynomial V L) :
    Polynomial.eval 1 (stretch p) = p := by
  have h : (Polynomial.evalRingHom 1).comp (stretch (V := V) (L := L)) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem piece_spec
    (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (q : ℕ → MvPolynomial V L) (s : ℕ)
    (hq : ∀ t < s, q t = (op t).denote q)
    (ψ : MvPolynomial W K →+* MvPolynomial V L)
    (hz : ∀ t < s, ψ (X (z t)) = C (constantCoeff (q t)))
    (hx : ∀ v, ψ (X (x v)) = X v)
    (t j : ℕ) (ht : t < s) :
    ψ (piece z x op t j) = (stretch (q t)).coeff j := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    rw [piece]
    cases j with
    | zero => exact (hz t ht).trans (stretch_coeff_zero _).symm
    | succ j =>
      have aux (i : Fin t) (b : ℕ) :
          ψ (piece z x op i.val b) = (stretch (q i)).coeff b := by
        apply ih i i.isLt
        exact lt_trans i.isLt ht
      have he := hq t ht
      cases ho : op t with
      | var v =>
        rw [ho] at he
        change q t = X v at he
        by_cases hj : j = 0 <;> simp [row, he, stretch, hx, hj, Polynomial.coeff_C]
      | lit c =>
        rw [ho] at he
        change q t = C c at he
        simp [row, he, stretch, Polynomial.coeff_C]
      | add i k =>
        rw [ho] at he
        change q t = q i + q k at he
        simp [row, he, aux]
      | mul i k =>
        rw [ho] at he
        change q t = q i * q k at he
        simp only [row, map_sum, map_mul, aux, he, Polynomial.coeff_mul]
        exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (stretch (q i)).coeff a * (stretch (q k)).coeff b) (j+1)).symm

#check Polynomial.natDegree_prod_le
#check Polynomial.natDegree_pow_le
#check Polynomial.natDegree_mul_le
#check Polynomial.natDegree_C
#check Polynomial.coeff_eq_zero_of_natDegree_lt
#check MvPolynomial.le_totalDegree
#check Finset.sum_subset
#check Finset.range_mono
#check Finsupp.prod
#check Finsupp.sum

end
end Ascent
```
