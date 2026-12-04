```lean
section MixedCompactPolynomial

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem mixed_compact_intertwiner_polynomial
    (T : F →L[ℂ] F) (R : E →L[ℂ] E) (J : E →L[ℂ] F)
    (h : IsCompactOperator ⇑(T.comp J - J.comp R)) (p : Polynomial ℂ) :
    IsCompactOperator ⇑((Polynomial.aeval T p).comp J - J.comp (Polynomial.aeval R p)) := by
  let D (b : F →L[ℂ] F) (a : E →L[ℂ] E) := b.comp J - J.comp a
  change IsCompactOperator ⇑(D (Polynomial.aeval T p) (Polynomial.aeval R p))
  have powers (n : ℕ) : IsCompactOperator ⇑(D (T ^ n) (R ^ n)) := by
    induction n with
    | zero =>
      have he : D 1 1 = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        exact sub_self (J x)
      rw [pow_zero, pow_zero, he]
      exact isCompactOperator_zero
    | succ n ih =>
      have he : D (T ^ (n + 1)) (R ^ (n + 1)) =
          T.comp (D (T ^ n) (R ^ n)) + (T.comp J - J.comp R).comp (R ^ n) := by
        apply ContinuousLinearMap.ext
        intro x
        rw [pow_succ' T n, pow_succ' R n]
        change T ((T ^ n) (J x)) - J (R ((R ^ n) x)) =
          T ((T ^ n) (J x) - J ((R ^ n) x)) +
            (T (J ((R ^ n) x)) - J (R ((R ^ n) x)))
        rw [map_sub]
        abel
      rw [he]
      exact (ih.clm_comp T).add (h.comp_clm (R ^ n))
  have hadd (a b : F →L[ℂ] F) (c d : E →L[ℂ] E) :
      D (a + b) (c + d) = D a c + D b d := by
    dsimp only [D]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel
  have hscale (c : ℂ) (a : F →L[ℂ] F) (b : E →L[ℂ] E) :
      D (c • a) (c • b) = c • D a b := by
    apply ContinuousLinearMap.ext
    intro x
    change c • a (J x) - J (c • b x) = c • (a (J x) - J (b x))
    rw [map_smul, smul_sub]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hadd]
    exact hp.add hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hscale]
    exact (powers n).smul c

theorem mixed_polynomial_compact_of_compact_corners
    (S : (E × F) →L[ℂ] (E × F)) (p q : Polynomial ℂ)
    (hB : IsCompactOperator ⇑(((ContinuousLinearMap.fst ℂ E F).comp S).comp
      (ContinuousLinearMap.inr ℂ E F)))
    (hp : IsCompactOperator ⇑(Polynomial.aeval
      (((ContinuousLinearMap.fst ℂ E F).comp S).comp (ContinuousLinearMap.inl ℂ E F)) p))
    (hq : IsCompactOperator ⇑(Polynomial.aeval
      (((ContinuousLinearMap.snd ℂ E F).comp S).comp (ContinuousLinearMap.inr ℂ E F)) q)) :
    IsCompactOperator ⇑(Polynomial.aeval S (q * p)) := by
  let i := ContinuousLinearMap.inl ℂ E F
  let j := ContinuousLinearMap.inr ℂ E F
  let r := ContinuousLinearMap.fst ℂ E F
  let s := ContinuousLinearMap.snd ℂ E F
  let A := (r.comp S).comp i
  let B := (r.comp S).comp j
  let D := (s.comp S).comp j
  change IsCompactOperator ⇑B at hB
  change IsCompactOperator ⇑(Polynomial.aeval A p) at hp
  change IsCompactOperator ⇑(Polynomial.aeval D q) at hq
  have split (x : E × F) : x = i (r x) + j (s x) := by
    rcases x with ⟨a, b⟩
    change (a,b) = (a + 0, 0 + b)
    simp
  have hr : IsCompactOperator ⇑(A.comp r - r.comp S) := by
    have he : A.comp r - r.comp S = -(B.comp s) := by
      apply ContinuousLinearMap.ext
      intro x
      change r (S (i (r x))) - r (S x) = -r (S (j (s x)))
      conv_lhs => arg 2; rw [split x, map_add, map_add]
      abel
    rw [he]
    exact (hB.comp_clm s).neg
  have hj : IsCompactOperator ⇑(S.comp j - j.comp D) := by
    have he : S.comp j - j.comp D = i.comp B := by
      apply ContinuousLinearMap.ext
      intro x
      change S (j x) - j (s (S (j x))) = i (r (S (j x)))
      exact sub_eq_iff_eq_add.mpr (split (S (j x)))
    rw [he]
    exact hB.clm_comp i
  let W := Polynomial.aeval S q
  let Z := Polynomial.aeval S p
  have hd₁ := mixed_compact_intertwiner_polynomial A S r hr p
  have hd₂ := mixed_compact_intertwiner_polynomial S D j hj q
  have htop : IsCompactOperator ⇑(r.comp Z) := by
    have he : r.comp Z = (Polynomial.aeval A p).comp r -
        ((Polynomial.aeval A p).comp r - r.comp Z) := by abel
    rw [he]
    exact (hp.comp_clm r).sub hd₁
  have hright : IsCompactOperator ⇑(W.comp j) := by
    have he : W.comp j = (W.comp j - j.comp (Polynomial.aeval D q)) +
        j.comp (Polynomial.aeval D q) := (sub_add_cancel ..).symm
    rw [he]
    exact hd₂.add (hq.clm_comp j)
  have he : W * Z = (W.comp i).comp (r.comp Z) + (W.comp j).comp (s.comp Z) := by
    apply ContinuousLinearMap.ext
    intro x
    change W (Z x) = W (i (r (Z x))) + W (j (s (Z x)))
    rw [← map_add, ← split]
  rw [map_mul]
  change IsCompactOperator ⇑(W * Z)
  rw [he]
  exact (htop.clm_comp (W.comp i)).add (hright.comp_clm (s.comp Z))

end MixedCompactPolynomial
```
