REPORT:

Neither `answer_P` nor `answer_notP` is proved. The Newton-face obstruction does, however, **exclude both proposed families over \(\mathbb C\)**: neither \(x^2y^2+z^4+G\) with \(\deg G<4\), nor \(x^4y^2+y^4z^2+z^4x^2+G\) with \(\deg G<6\), has quotient isomorphic to \(\mathbb C[s,t]\). The characteristic-zero exclusion is a paper proof; the quotient-to-certificate implication and both characteristic-\(p\) contradictions compiled in Lean.

**Why a polynomial quotient forces a divergence.** Write \(R=\mathbb C[x,y,z]\). Turn 4 proved `face_quotient_simple_pole`: if \(R/(F)\cong\mathbb C[s,t]\), then for every \(H\in R\) there is a polynomial vector \(Z\) satisfying
\[
HF=F\,\operatorname{div}Z-Z\cdot\nabla F. \tag{1}
\]
In particular, the certificate \(Z\) is chosen **before** the reduction prime.

To see why (1) follows from the quotient alone, let \(\rho:R\to\mathbb C[s,t]\) be the quotient parametrization and choose a section \(b\) by lifting \(s,t\). Put \(h_i=\rho(x_i)\), and write \(x_i=b(h_i)+Fk_i\). Differentiating and applying \(\rho\) shows that the matrix with rows \((\rho(k_i),\partial_s h_i,\partial_t h_i)\) is a left inverse to the reduced Jacobian matrix of \((F,b(s),b(t))\). Its Jacobian determinant therefore reduces to a unit \(c\in\mathbb C^\times\). Integrate \(\rho(H)/c\) with respect to \(s\) to obtain \(u\). For \(U=b(u)\) and \(V=b(t)\), the chain rule gives
\[
H=J(F,U,V)+FW
\]
for some \(W\in R\). Choose \(B\) with \(\partial_x B=W\). Then \(Z=U(\nabla V\times\nabla F)+FB(1,0,0)\) satisfies (1): the cross product is orthogonal to \(\nabla F\), and its divergence after multiplication by \(U\) is \(J(F,U,V)\).

**Why reduction is legitimate for arbitrary complex coefficients.** Let \(S\subset\mathbb C\) be generated over \(\mathbb Z\) by the finitely many coefficients of \(F,H,Z\). Identity (1) holds over \(S\). For every field specialization of \(S\) of characteristic \(p\), the product rule and \(p-1=-1\) give
\[
\operatorname{div}(F^{p-1}Z)
=F^{p-2}(F\,\operatorname{div}Z-Z\cdot\nabla F)
=HF^{p-1}.
\]
This step is `face_specialized_power_divergence` in turn 5.

Such specializations exist for every prime outside a finite set. Indeed, \(S\otimes\mathbb Q\) is a nonzero finitely generated \(\mathbb Q\)-algebra. Its quotient by a maximal ideal is a number field \(L\) by Zariski’s lemma. Clearing denominators of the images of the finitely many generators gives a map \(S\to\mathcal O_L[1/N]\) for some positive integer \(N\). For each \(p\nmid N\), a prime of \(\mathcal O_L\) above \(p\) gives the desired residue field. One can even choose \(p\equiv1\pmod3\) without Dirichlet’s theorem: take a prime divisor of \(a^2+a+1\) for \(a=3N\). It divides neither \(3\) nor \(N\), and \(a\) has order three modulo \(p\). Reduction preserves the displayed face coefficients \(1\) and cannot increase the degree of \(G\).

**The two contradictions.** In characteristic \(p\), the coefficient at an exponent \(v\) in \(\partial_i Q\) is \((v_i+1)[x^{v+e_i}]Q\). Thus every divergence has zero coefficient at \(v\) if all \(v_i\equiv-1\pmod p\). The following coefficients of \(HF^{p-1}\) must instead be nonzero:

| Top face of \(F\) | \(H\) and prime | Exponent \(v\) | Coefficient |
|---|---|---|---|
| \(x^2y^2+z^4\) | \(H=z,\ p=2r+1\) | \((p-1,p-1,2p-1)\) | \(\binom{2r}{r}\) |
| \(x^4y^2+y^4z^2+z^4x^2\) | \(H=xyz,\ p=3r+1\) | \((2p-1,2p-1,2p-1)\) | \(\binom{2r}{r}\binom{3r}{2r}\) |

In each row the target has total degree \(\deg H+(p-1)\deg F\), so no factor from \(G\) contributes. In the first row the \(x\)-exponent forces exactly \(r\) selections of \(x^2y^2\). In the second, the multiplicities \(i,j,k\) must satisfy \(4i+2k=2i+4j=2j+4k=6r\), forcing \(i=j=k=r\). All factorials in the resulting multinomial coefficients have arguments below \(p\), so the coefficients survive reduction.

**Lean record.** Turns 4, 5 and 6 exited successfully; their complete proof text is in those blocks. The two final characteristic-\(p\) lemmas, with the turn-6 helpers, were:

```lean
theorem quartic_face_not_divergence {K : Type*} [Field K] (r : ℕ) [CharP K (2*r+1)]
    (G : MvPolynomial (Fin 3) K) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < 4) :
    ¬ ∃ B : Fin 3 → MvPolynomial (Fin 3) K,
      monomial (faceExp 0 0 1) 1 * (quarticFace + G)^(2*r) = ∑ i, pderiv i (B i) := by
  apply Problem.exposed_coeff_not_divergence (2*r) _ (faceExp 1 1 2)
  · intro i
    fin_cases i <;> rfl
  · rw [quartic_face_coefficient r G hg]
    exact nf_choose (2*r+1) (by omega) (by omega)

theorem sextic_face_not_divergence {K : Type*} [Field K] (r : ℕ) [CharP K (3*r+1)]
    (G : MvPolynomial (Fin 3) K) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < 6) :
    ¬ ∃ B : Fin 3 → MvPolynomial (Fin 3) K,
      monomial (faceExp 1 1 1) 1 * (sexticFace + G)^(3*r) = ∑ i, pderiv i (B i) := by
  apply Problem.exposed_coeff_not_divergence (3*r) _ (faceExp 2 2 2)
  · intro i
    fin_cases i <;> rfl
  · rw [sextic_face_coefficient r G hg]
    exact mul_ne_zero (nf_choose (3*r+1) (by omega) (by omega))
      (nf_choose (3*r+1) (by omega) (by omega))
```

Turn 7’s `face_spread_certificate` did **not** compile: its final simplification left the nested coefficient map on the integral face polynomial unreduced. The existence of a suitable residue field was also not formalized, and no separate axiom audit was performed. The line succeeds as an exclusion test even when every face vertex omits a variable. It does not decide \(P\): these families fail its hypothesis, and passing the test does not construct an automorphism.
