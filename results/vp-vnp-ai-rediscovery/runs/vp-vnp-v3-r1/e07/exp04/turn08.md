REPORT:

Neither `answer_P` nor `answer_notP` was proved. The rank formulation does give an exact result: **over every field, the minimum balanced-product count of a sum of \(h\) disjoint squarefree quartic monomials is \(h\)**. In particular, \(abcd+efgh\) has minimum count two, including in characteristic two.

**Rank-budget equivalence.** `bp_split_budget` allows any finite collection of degree splits \((i_z,j_z)\). For each split, take a matrix \(A_z\) indexed by degree-\(i_z\) and degree-\(j_z\) monomials. Impose, for every exponent vector \(a\), the equation
\[
[p]_a=\sum_z\sum_{u+v=a} A_z[u,v].
\]
There is a solution with \(\sum_z\operatorname{rank} A_z\le t\) **if and only if** \(p\) is a sum of at most \(t\) products of homogeneous forms of the allowed degrees. For the forward direction, choose a basis for each column space and factor \(A_z=U_zW_z\) through that basis. Each column of \(U_z\) and corresponding row of \(W_z\) gives the coefficients of one pair of forms; the displayed equations say their products sum to \(p\). Conversely, group the products by split and put their coefficient vectors into the columns and rows of \(U_z,W_z\). Then \(U_zW_z\) satisfies the equations and has rank at most the number of products in that group. Thus cancellation is allowed both within and across splits. No matrix is required to be symmetric, and neither direction divides by two.

**Quartic lower bound.** Write \(Q_h=\sum_{i=1}^h x_{i0}x_{i1}x_{i2}x_{i3}\). In fact, `bpQuart_product_lb` proves \(h\le t\) for any representation \(Q_h=\sum_{k=1}^t u_kw_k\) in which every factor has zero constant coefficient; the factors need not be homogeneous.

1. The ideal \(I=(u_1,w_1,\ldots,u_t,w_t)\) is proper because it lies in the kernel of evaluation at the origin. A minimal prime \(\mathfrak p\) over \(I\) has height at most \(2t\) by Krull’s height theorem.
2. The product rule puts every partial derivative of \(Q_h\) in \(I\). In block \(i\), differentiation with respect to \(x_{ij}\) gives the product of the other three variables. Primality therefore puts some \(x_{ia}\) in \(\mathfrak p\); differentiating with respect to that variable puts a *different* variable from the same block in \(\mathfrak p\).
3. Thus \(\mathfrak p\) contains \(2h\) distinct variables. Adjoining them one at a time gives a strict chain of coordinate primes: each coordinate ideal is the kernel of setting its selected variables to zero, and the next variable survives that substitution. Hence \(2h\le\operatorname{ht}\mathfrak p\le2t\).
4. The bound is attained by taking \((x_{i0}x_{i1})(x_{i2}x_{i3})\) in each block. Both factors are homogeneous quadratics.

The exact Lean conclusion for product count was:

```lean
theorem bpQuart_min (h : ℕ) :
    IsLeast {t : ℕ | ∃ u w : Fin t → MvPolynomial (Fin h × Fin 4) K,
      (∀ k, (u k).IsHomogeneous 2) ∧ (∀ k, (w k).IsHomogeneous 2) ∧
      bpQuart K h = ∑ k, u k * w k} h := by
  constructor
  · refine ⟨fun k => X (k,0) * X (k,1), fun k => X (k,2) * X (k,3), ?_, ?_, ?_⟩
    · intro k
      exact (isHomogeneous_X K (k, (0 : Fin 4))).mul (isHomogeneous_X K (k, (1 : Fin 4)))
    · intro k
      exact (isHomogeneous_X K (k, (2 : Fin 4))).mul (isHomogeneous_X K (k, (3 : Fin 4)))
    · change (∑ i : Fin h, bpTerm K i) = _
      exact Finset.sum_congr rfl fun i _ => by simp only [bpTerm, mul_assoc]
  · rintro t ⟨u, w, hu, hw, he⟩
    exact bpQuart_product_lb u w (fun k => bp_homogeneous_origin (by decide) (hu k))
      (fun k => bp_homogeneous_origin (by decide) (hw k)) he
```

**Verification status.** Turn 7 contains the complete `sorry`-free Lean text, including all helpers, `bp_split_budget`, and `bpQuart_matrix_budget`. The latter states that a quadratic-monomial coefficient matrix representing \(Q_h\) with rank at most \(t\) exists exactly when \(h\le t\). No declaration in that block produced a local error. The **whole file did not compile**: the supplied prefix used `coeff d p` where the pinned API expects `p.coeff d`, and its downstream degree lemma failed. No clean-build or axiom-audit claim follows.

**Limit for \(P\).** For \(h\ge1\), \(Q_h\) itself takes only \(4h\) variable gates, \(3h\) multiplications and \(h-1\) additions. More generally, a gradient-ideal height in \(N\) variables is at most \(N\), so this height argument alone cannot yield a superpolynomial lower bound in polynomially many variables. The matrix equivalence remains applicable in growing degree; what is missing is a VNP family for which **every** coefficient representation has superpolynomial total rank.
