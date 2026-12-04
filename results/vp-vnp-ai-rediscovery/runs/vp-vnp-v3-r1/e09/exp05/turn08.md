REPORT:

Neither `answer_P` nor `answer_notP` is proved. I established the **single-layout and pooled certificate equivalences by mathematical argument**. The \(h+1\) probe threshold is sharp in general. The remaining gap to `answer_P` is not the compression step: it is proving that the required certificates exist for the circuit families at every exponent.

**Single layout.** Let \(D(c;X)\in\mathbb Z[c_1,\ldots,c_h][X_1,\ldots,X_v]\) be the layout output minus the target. Take \(k>h\) disjoint \(v\)-tuples of indeterminates \(T_j\), put \(B=\mathbb Z[T_1,\ldots,T_k]\), and set
\[
I=(D(c;T_1),\ldots,D(c;T_k))\subseteq B[c_1,\ldots,c_h].
\]
Then \(I\cap B\) contains a polynomial of coefficient gcd \(1\) **if and only if** there is no field \(K\) and no \(a\in K^h\) with \(D(a;X)=0\) as a polynomial.

1. An integer polynomial is primitive exactly when its image is nonzero over every field: a prime kills all its coefficients exactly when it divides their gcd. Primitive polynomials form a multiplicative set \(S\), since a polynomial ring over a field is a domain.
2. If \(a\) fits over \(K\), the map \(B[c]\to K[T]\) sending \(c\) to \(a\) kills \(I\) but kills no member of \(S\). Thus there is no certificate. This does not require distinct probe points in \(K\), even when \(K\) is finite.
3. Conversely, if \(I\cap S=\varnothing\), take a prime \(\mathfrak q\supseteq I\) disjoint from \(S\), and let \(L=\operatorname{Frac}(B[c]/\mathfrak q)\). Write \(a,t\) for the images of \(c,T\) and \(K_0\) for the prime field of \(L\). All \(kv\) probe coordinates are algebraically independent over \(K_0\). Indeed, a nonzero relation over \(K_0\) lifts, after clearing denominators in characteristic zero, to an integer polynomial \(p\) vanishing at \(t\). Write \(p=gq\) with \(q\) primitive. In characteristic zero \(g\ne0\); in characteristic \(p_0>0\), at least one lifted coefficient is nonzero modulo \(p_0\), so \(p_0\nmid g\). Thus \(q(t)=0\), contradicting disjointness.
4. Put \(E=K_0(a_1,\ldots,a_h)\), of transcendence degree at most \(h\) over \(K_0\). If \(v>0\) and \(D(a;X)\ne0\), each block \(t_j\) satisfies this nonzero polynomial over \(E\). It stays nonzero after adjoining the preceding blocks, so adjoining \(t_j\) increases transcendence degree by at most \(v-1\). Consequently
   \[
   kv\ \le\ \operatorname{trdeg}_{K_0}E(t_1,\ldots,t_k)
      \ \le\ h+k(v-1),
   \]
   contradicting \(k>h\). Hence \(a\) fits over \(L\). If \(v=0\), the first generator already gives \(D(a)=0\), since \(k\ge1\).

**Sharpness and exact test.** Take \(D(c;X)=\prod_{i=1}^h(X-c_i)\). It is monic and never fits the zero target. Yet for \(k\le h\), substituting \(c_j=T_j\) for \(j\le k\) kills every generator while fixing \(B\), so \(I\cap B=0\). At \(k=h+1\) there is an explicit primitive certificate: the Vandermonde determinant on the probes. Modulo \(I\), the monic equation expresses the column \((T_j^h)_j\) as a linear combination of the preceding power columns, so the determinant vanishes. Its expansion has distinct monomials with coefficients \(\pm1\).

For the requested square example, \(g(t)=(2c-1)t+c^2\). The elimination gives **\(T_1-T_2\) itself**, without dividing by \(2\) or excluding any characteristic. These Lean declarations produced no local errors in turn 1:

```lean
theorem probe_square_identity {A : Type*} [CommRing A] (c t₁ t₂ : A) :
    let g := fun t : A => (t + c)^2 - t^2 - t
    4 * (t₁ * g t₂ - t₂ * g t₁) - (2*c + 1) * (g t₁ - g t₂) = t₁ - t₂ := by
  dsimp
  ring

theorem probe_square_mem {A : Type*} [CommRing A] (I : Ideal A) (c t₁ t₂ : A)
    (h₁ : (t₁ + c)^2 - t₁^2 - t₁ ∈ I) (h₂ : (t₂ + c)^2 - t₂^2 - t₂ ∈ I) :
    t₁ - t₂ ∈ I := by
  rw [← probe_square_identity c t₁ t₂]
  exact I.sub_mem
    (I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ h₂) (I.mul_mem_left _ h₁)))
    (I.mul_mem_left _ (I.sub_mem h₁ h₂))
```

**Pooling across fields.** Give each index \(n\) a finite set of layouts \(\mathcal L_n\). Use separate parameters and probe variables for each layout, with more probe blocks than parameters for that layout. In the common integer polynomial ring form
\[
J=\sum_n\prod_{\ell\in\mathcal L_n} I_{n,\ell}.
\]
Then \(J\) contains a primitive probe-only polynomial **if and only if** there is no one field in which every index has a fitting layout.

If such a field exists, choose a fit at each index, assign arbitrary values to unused parameters, and keep all probes indeterminate. One factor of each product maps to zero, so \(J\) maps to zero; primitive probe polynomials survive. Conversely, if there is no certificate, the disjoint-prime construction gives one field \(L\) with all probes jointly independent over its prime field. At every index the prime contains the product, hence contains at least one factor: otherwise choosing an element outside the prime from each factor would give a product outside the prime. Apply the single-layout dimension argument to that factor using only its own parameters and probes. This gives a fit at every index **in the same \(L\)**. A certificate uses only finitely many indices because membership in a sum of ideals uses a finite sum.

For a concrete example where neither index obstructs every field, \(2X\) fits zero exactly in characteristic two, while \((2c-1)X\) can fit zero exactly outside characteristic two. Their pooled ideal has the primitive certificate \(tu\). The Lean text that produced no local errors in turn 6 is:

```lean
theorem probe_mixed_characteristic_mem {A : Type} [CommRing A] (I : Ideal A)
    (c t u : A) (h₂ : 2 * t ∈ I) (hodd : (2 * c - 1) * u ∈ I) :
    t * u ∈ I := by
  have he : c * u * (2 * t) - t * ((2 * c - 1) * u) = t * u := by ring
  exact he ▸ I.sub_mem (I.mul_mem_left _ h₂) (I.mul_mem_left _ hodd)
```

**Lean status.** The text for the disjoint-prime equivalence `probe_certificate_iff` is in turn 2; `probe_integer_normalize` and `probe_generic_kernel` in turn 5; `probe_independent_over_int_image` and the product/kernel and pooling lemmas in turn 6. Those declarations produced no local errors. This is **not** a clean whole-file build: the supplied prefix failed at l09’s `coeff d p` and downstream at l11. Turn 7 returned no output artifact, so neither its threshold theorem nor its rank lemma is counted as checked. The general transcendence-degree argument above remains informal. It gives a characteristic-preserving way to compress feasibility equations, not an asymptotic circuit lower bound or a collapse algorithm.
