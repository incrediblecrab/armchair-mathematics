```lean
namespace Ascent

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

#check MvPolynomial.homogeneousComponent
#check MvPolynomial.homogeneousComponent_C
#check MvPolynomial.homogeneousComponent_X
#check MvPolynomial.homogeneousComponent_mul
#check MvPolynomial.homogeneousComponent_zero
#check MvPolynomial.sum_homogeneousComponent
#check MvPolynomial.homogeneousComponent_eq_zero
#check MvPolynomial.constantCoeff
#check MvPolynomial.totalDegree_finset_sum
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_X
#check Finset.mem_antidiagonal
#check MvPolynomial.eval₂Hom
#check MvPolynomial.ringHom_ext

end Ascent
```
