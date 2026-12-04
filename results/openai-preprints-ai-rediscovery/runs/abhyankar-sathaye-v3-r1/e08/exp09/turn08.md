REPORT:

Neither `answer_P` nor `answer_notP` was proved. The section chart in the question has **field degree exactly \(r\)**. Its unique affine zero contributes \(1\); a single rational boundary point contributes \(r-1\). Thus \(r=1\) requires a denominator repair, whereas for \(r>1\) no denominator can repair this lift.

**Exact computation.** The variables \(x,S,T\) are polynomial coordinates: \(y=S-x^m\) and \(z=T+x^{m+1}\). Modulo \(T\), the proposed lift satisfies \(V=x+S^2\), so \(S,V\) give coordinates on the zero fiber. Put \(K=\mathbb C(S,V)\) and \(a=V-S^2\ne0\). The generic section curve has ring
\[
B=K[x,T]/(x+Tx^r-a)=K[x,x^{-1}].
\]
Indeed, \(x^{-1}=(1+Tx^{r-1})/a\) in the quotient, and conversely \(T=(a-x)/x^r\) in the Laurent ring. These substitutions are inverse. With \(u=x^{-1}\), the smooth projective model is \(\mathbb P^1_K\), and
\[
T=a u^{r-1}(u-a^{-1}),\qquad
\operatorname{div}(T)=[a^{-1}]+(r-1)[0]-r[\infty].
\]
All three points are \(K\)-rational. The affine curve omits \(u=0,\infty\), so \(u=a^{-1}\) is its only zero and is simple. The field degree is \(r\): for an independent parameter \(t\), the polynomial \(aU^{r-1}(U-a^{-1})-t\) is prime in \(K[t,U]\) because its quotient is \(K[U]\). Its leading coefficient in \(U\) is a unit, so it remains irreducible in \(K(t)[U]\) by Gauss's lemma. Taking \(t=T\) gives \([K(u):K(T)]=r\).

- **\(r=1\).** Here \(x=a/(T+1)\). The denominator is necessary: if \(x=p(T)/q(T)\), then \(u\,p(au-1)=q(au-1)\); setting \(u=0\) gives \(q(-1)=0\). It also suffices: dividing \(V-S^2\) by \(T+1\) in the ambient polynomial ring recovers \(x\), hence \(y,z\). The original chart itself does not have a polynomial inverse.
- **\(r>1\).** Recovering \(x\) rationally would recover \(u=1/x\), contradicting the degree computation. But changing the lift to \(V'=V-Tx^r=x+S^2\) preserves its residue modulo \(T\) and gives a polynomial inverse: \(x=V'-S^2,\ y=S-x^m,\ z=T+x^{m+1}\). The obstruction is to the chosen lift, not to \(T\) being a coordinate.

**General diagnostic.** Let \(q:R\to A=R/(F)\) be the quotient and \(b:A\to R\) a polynomial section. For \(k=\operatorname{Frac}(A)\), localizing \(R\) at \(b(A\setminus\{0\})\) gives a ring \(B\) with \(B/(F)=k\): a fraction maps to the quotient of its residues, and it maps to zero exactly when its numerator lies in \((F)\). In the setting of \(P\), \(B\) is a regular, finite-type \(k\)-domain of dimension one: it is a localization of the ambient polynomial ring and its fraction field has transcendence degree one over \(k\). Thus the sole affine zero is rational, and \(F\) generates the maximal ideal of its discrete valuation ring, so its order is one.

On the smooth projective model, the finite map defined by \(F\) consequently satisfies
\[
[\operatorname{Frac}(R):k(F)]
=1+\sum_{\substack{Q\text{ at the boundary}\\ \operatorname{ord}_Q(F)>0}}
\operatorname{ord}_Q(F)\,[\kappa(Q):k].
\]
Indeed, over the local ring of \(0\in\mathbb P^1_k\) the finite algebra is torsion-free, hence free of rank equal to the field degree. Reducing modulo the parameter computes that rank as the sum of the local lengths weighted by residue degrees. The affine zero supplies the first summand. In particular, **no boundary zero** is the criterion for birationality; it does not assert that the rational inverse is polynomial.

**Lean record.** The exact reusable Lean texts are the following ranges of the submitted blocks, with no `sorry`:

| Source | Declarations and scope |
|---|---|
| Turn 3, `open scoped Polynomial` through `end` | `sectionTime_formula`, `sectionTime_degree`, `sectionTime_multiplicity`, `section_no_rational_inverse`, `sectionTime_recovers_x_iff`, and `sectionTime_denominator`. Clean exit. |
| Turn 4, `theorem section_generic_affine_zero` through its final `rw` | Constructs the surjection from the localized ring to the fraction field and identifies its kernel with \((F)\). Clean exit. |
| Turn 5, both declarations before the first `#check` | `section_simple_on_model` proves \(t\in P\setminus P^2\) under the stated model-map hypotheses. `section_degree_boundary_sum` separates the distinguished summand **assuming** its ramification index and residue degree are one. Both proofs elaborated; the later `#find` searches timed out. |
| Turn 7, `open scoped Polynomial` through the final `:= hd` | `section_relation_dvd`, `section_relation_degree`, `section_relation_prime`, and `section_generic_field_degree` prove the graph relation and the exact `AdjoinRoot` field degree for any positive-degree polynomial. Clean exit. |

In particular, the compiled rational-recovery criterion, using the helpers in turn 3, is:

```lean
theorem sectionTime_recovers_x_iff {a : K} (ha : a ≠ 0) (s : ℕ) :
    (∃ p q : K[X], q.comp (sectionTime a s) ≠ 0 ∧
      Polynomial.X * p.comp (sectionTime a s) = q.comp (sectionTime a s)) ↔ s = 0 := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    by_contra hs
    have hd : 1 < (sectionTime a s).natDegree := by rw [sectionTime_degree ha]; omega
    have hp : p.comp (sectionTime a s) ≠ 0 := by
      intro hz
      exact hq (by rw [← h, hz, mul_zero])
    exact section_no_rational_inverse _ q p hd hp h.symm
  · rintro rfl
    have h : (Polynomial.X + 1).comp (sectionTime a 0) = Polynomial.X * Polynomial.C a := by
      calc
        _ = sectionTime a 0 + 1 := by rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
        _ = _ := by rw [sectionTime_formula ha, pow_one, pow_zero, sub_add_cancel, mul_comm]
    refine ⟨Polynomial.C a, Polynomial.X + 1, ?_, ?_⟩
    · rw [h]
      exact mul_ne_zero Polynomial.X_ne_zero (by simpa using ha)
    · rw [Polynomial.C_comp, h]
```

Here \(s=r-1\). The general projective-model argument was not assembled end-to-end in Lean, and no separate axiom audit was performed. The line succeeds as a lift-selection diagnostic. What remains missing for \(P\) is a reason that **some** lift eliminates all boundary zeros for arbitrary \(F\), and then a way to repair any remaining inverse denominators.
