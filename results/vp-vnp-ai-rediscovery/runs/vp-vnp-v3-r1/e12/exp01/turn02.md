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

theorem encode {V L : Type} [Field L] {p : MvPolynomial V L} {s : ℕ}
    (hp : Computes p s) :
    ∃ (q : ℕ → MvPolynomial V L) (op : (t : ℕ) → Op V L t),
      (∀ t < s, q t = (op t).denote q) ∧ ∃ k < s, q k = p := by
  classical
  obtain ⟨q, hq, hout⟩ := hp
  have hex (t : ℕ) : ∃ o : Op V L t, t < s → q t = o.denote q := by
    by_cases h : t < s
    · rcases hq t h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
      · exact ⟨.var v, fun _ => hv⟩
      · exact ⟨.lit c, fun _ => hc⟩
      · exact ⟨.add ⟨i, hi⟩ ⟨j, hj⟩, fun _ => ha⟩
      · exact ⟨.mul ⟨i, hi⟩ ⟨j, hj⟩, fun _ => hm⟩
    · exact ⟨.lit 0, fun ht => (h ht).elim⟩
  exact ⟨q, fun t => (hex t).choose, fun t => (hex t).choose_spec, hout⟩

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
  | h t ih =>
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

def stretch {L V : Type} [Field L] :
    MvPolynomial V L →+* Polynomial (MvPolynomial V L) :=
  eval₂Hom (Polynomial.C.comp (MvPolynomial.C : L →+* MvPolynomial V L))
    (fun v => Polynomial.C (X v) * Polynomial.X)

#check Polynomial.coeff_mul
#check Finset.Nat.sum_antidiagonal_eq_sum_range_succ
#check Polynomial.coeff_X
#check Polynomial.coeff_mul_X
#check Polynomial.coeff_C_mul
#check Polynomial.constantCoeff
#check Polynomial.coeff_zero_eq_constantCoeff
#check Polynomial.evalRingHom
#check Polynomial.eval_eq_sum_range
#check Polynomial.natDegree_le_iff_coeff_eq_zero
#check MvPolynomial.eval₂Hom_monomial
#check MvPolynomial.eval₂Hom_C
#check MvPolynomial.eval₂Hom_X
#check MvPolynomial.coeff_homogeneousComponent
#check MvPolynomial.coeff_mul_X
#check Polynomial.natDegree_sum_le_of_forall_le

end
end Ascent
```
