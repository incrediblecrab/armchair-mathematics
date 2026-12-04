```lean
section MixedCorner

variable {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup D] [NormedSpace ℂ D]

def MixedFactors (A : E →L[ℂ] F) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (u : E →L[ℂ] K) (v : K →L[ℂ] F), ∀ x, A x = v (u x)

theorem mixedFactors_pre (L : D →L[ℂ] E) {A : E →L[ℂ] F}
    (h : MixedFactors A) : MixedFactors (A.comp L) := by
  obtain ⟨K, g, k, c, u, v, huv⟩ := h
  exact ⟨K, g, k, c, u.comp L, v, fun x => huv (L x)⟩

theorem mixedFactors_post (L : F →L[ℂ] D) {A : E →L[ℂ] F}
    (h : MixedFactors A) : MixedFactors (L.comp A) := by
  obtain ⟨K, g, k, c, u, v, huv⟩ := h
  exact ⟨K, g, k, c, u, L.comp v, fun x => congrArg L (huv x)⟩

theorem mixedFactors_smul (a : ℂ) {A : E →L[ℂ] F}
    (h : MixedFactors A) : MixedFactors (a • A) := by
  obtain ⟨K, g, k, c, u, v, huv⟩ := h
  exact ⟨K, g, k, c, u, a • v, fun x => congrArg (fun y : F => a • y) (huv x)⟩

theorem mixedFactors_add {A B : E →L[ℂ] F}
    (hA : MixedFactors A) (hB : MixedFactors B) : MixedFactors (A + B) := by
  obtain ⟨G, gG, iG, cG, u, v, hu⟩ := hA
  obtain ⟨K, gK, iK, cK, s, t, hs⟩ := hB
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ G K
  refine ⟨WithLp 2 (G × K), inferInstance, inferInstance, inferInstance,
    e.symm.toContinuousLinearMap.comp (u.prod s),
    (v.coprod t).comp e.toContinuousLinearMap, fun x => ?_⟩
  change A x + B x = (v.coprod t) (e (e.symm (u x, s x)))
  rw [e.apply_symm_apply, hu x, hs x]
  rfl

theorem mixedFactors_iff_of_defect {A B : E →L[ℂ] F}
    (hd : MixedFactors (A - B)) : MixedFactors A ↔ MixedFactors B := by
  constructor
  · intro h
    have he : B = A + (-1 : ℂ) • (A - B) := by rw [neg_one_smul]; abel
    rw [he]
    exact mixedFactors_add h (mixedFactors_smul _ hd)
  · intro h
    simpa only [sub_add_cancel] using mixedFactors_add hd h

theorem mixed_polynomial_defect (S : F →L[ℂ] F) (A : E →L[ℂ] E)
    (i : E →L[ℂ] F) (r : F →L[ℂ] E)
    (h0 : MixedFactors ((1 : F →L[ℂ] F) - i.comp r))
    (h1 : MixedFactors (S.comp i - i.comp A)) (p : Polynomial ℂ) :
    MixedFactors (Polynomial.aeval S p - (i.comp (Polynomial.aeval A p)).comp r) := by
  let L (b : E →L[ℂ] E) := (i.comp b).comp r
  change MixedFactors (Polynomial.aeval S p - L (Polynomial.aeval A p))
  have powers (n : ℕ) : MixedFactors (S ^ n - L (A ^ n)) := by
    induction n with
    | zero =>
      have hone : L (1 : E →L[ℂ] E) = i.comp r := by
        apply ContinuousLinearMap.ext
        intro x
        rfl
      simpa only [pow_zero, hone] using h0
    | succ n ih =>
      have heq : S ^ (n + 1) - L (A ^ (n + 1)) =
          S.comp (S ^ n - L (A ^ n)) +
            (S.comp i - i.comp A).comp ((A ^ n).comp r) := by
        rw [pow_succ' S n, pow_succ' A n]
        apply ContinuousLinearMap.ext
        intro x
        change S ((S ^ n) x) - i (A ((A ^ n) (r x))) =
          S ((S ^ n) x - i ((A ^ n) (r x))) +
            (S (i ((A ^ n) (r x))) - i (A ((A ^ n) (r x))))
        rw [map_sub]
        abel
      rw [heq]
      exact mixedFactors_add (mixedFactors_post S ih) (mixedFactors_pre _ h1)
  have hadd (a b : F →L[ℂ] F) (c d : E →L[ℂ] E) :
      (a + b) - L (c + d) = (a - L c) + (b - L d) := by
    apply ContinuousLinearMap.ext
    intro x
    change a x + b x - i (c (r x) + d (r x)) =
      (a x - i (c (r x))) + (b x - i (d (r x)))
    rw [map_add]
    abel
  have hscale (c : ℂ) (a : F →L[ℂ] F) (b : E →L[ℂ] E) :
      c • a - L (c • b) = c • (a - L b) := by
    apply ContinuousLinearMap.ext
    intro x
    change c • a x - i (c • b (r x)) = c • (a x - i (b (r x)))
    rw [map_smul, smul_sub]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, hadd] using mixedFactors_add hp hq
  | monomial n a =>
    simpa only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, hscale] using mixedFactors_smul a (powers n)

theorem mixed_corner_polynomial_iff
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : (E × K) →L[ℂ] (E × K)) (p : Polynomial ℂ) :
    MixedFactors (Polynomial.aeval S p) ↔
      MixedFactors (Polynomial.aeval (((ContinuousLinearMap.fst ℂ E K).comp S).comp
        (ContinuousLinearMap.inl ℂ E K)) p) := by
  let i := ContinuousLinearMap.inl ℂ E K
  let r := ContinuousLinearMap.fst ℂ E K
  let A := (r.comp S).comp i
  change MixedFactors (Polynomial.aeval S p) ↔ MixedFactors (Polynomial.aeval A p)
  have h0 : MixedFactors ((1 : (E × K) →L[ℂ] (E × K)) - i.comp r) := by
    refine ⟨K, inferInstance, inferInstance, inferInstance,
      ContinuousLinearMap.snd ℂ E K, ContinuousLinearMap.inr ℂ E K, ?_⟩
    rintro ⟨x, y⟩
    change (x - x, y - 0) = (0, y)
    simp
  have h1 : MixedFactors (S.comp i - i.comp A) := by
    have he : S.comp i - i.comp A =
        ((1 : (E × K) →L[ℂ] (E × K)) - i.comp r).comp (S.comp i) := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [he]
    exact mixedFactors_pre _ h0
  refine (mixedFactors_iff_of_defect (mixed_polynomial_defect S A i r h0 h1 p)).trans ?_
  constructor
  · intro h
    have ht := mixedFactors_pre i (mixedFactors_post r h)
    have he : (r.comp ((i.comp (Polynomial.aeval A p)).comp r)).comp i =
        Polynomial.aeval A p := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rwa [he] at ht
  · exact fun h => mixedFactors_pre r (mixedFactors_post i h)

end MixedCorner
```
