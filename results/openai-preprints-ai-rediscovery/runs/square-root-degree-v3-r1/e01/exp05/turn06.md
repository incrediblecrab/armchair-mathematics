REPORT: Neither `answer_P` nor `answer_notP` was proved. The strongest exclusion is that **no monotone Boolean gate on at most 15 bits has an interior crossing \(R(p)=p\) or \(R(p)=1-p\) with \(R'(p)^2>\deg(f)\)**. This was established by exact rational computation, not in Lean. The proposed five-triple search is therefore dead, even without its restrictions on the crossing interval and degree.

**Exact table searches.** For a block-count table \(F\), the coefficient of \(\prod_j\binom{k_j}{a_j}\) is the mixed forward difference \(\Delta^a F(0)\). On the bit cube, \(\binom{k_j}{a_j}\) is the sum of all squarefree monomials of size \(a_j\) in block \(j\). Thus the largest \(\sum_j a_j\) with nonzero difference is the exact multilinear degree, unchanged by conversion to sign coordinates.

| Block sizes | Upper sets | Degree histogram, written `degree:count` |
|---|---:|---|
| \(8,8\) | 48,620 | `0:2, 8:16, 16:48602` |
| \(3,3,3\) | 232,848 | `0:2, 3:9, 5:24, 6:162, 7:60, 8:2604, 9:229987` |

Both crossing equations were tested by integer Bernstein subdivision for every nonconstant table of less than full degree. There were no hits and no unresolved intervals. Full degree needs no search: if \(G\) is the \(0/1\) output and \(K\) the Hamming weight under independent Bernoulli-\(p\) inputs, differentiating the finite expectation gives \(p(1-p)R'(p)=\operatorname{Cov}(G,K)\). Cauchy–Schwarz and \(\operatorname{Var}(K)=np(1-p)\) give
\[
p(1-p)R'(p)^2\le nR(p)(1-R(p)).
\]
At either crossing the variance factors coincide, so \(R'(p)^2\le n\).

**Why the 15-bit exclusion is stronger.** Pad with dummy bits to \(n=15\). For a nonconstant monotone gate let \(b_k\) be its mean on Hamming layer \(k\). Then \(q_k=b_{k+1}-b_k\ge0\), by coupling consecutive layers by adding a uniformly chosen missing bit, and \(\sum_{k=0}^{14}q_k=1\). If the gate has degree \(d\), then \(b_k\) is polynomial in \(k\) of degree at most \(d\): the layer mean of a size-\(j\) monomial is \(\binom{k}{j}/\binom{15}{j}\). Hence \(q_k\) is polynomial of degree at most \(d-1\).

The computation relaxed the gate to *any* such vector \(q\). At a vertex of this polytope, at least \(d-1\) entries must vanish: with fewer zeros there is a nonzero polynomial perturbation preserving those zeros and the sum, feasible in both directions for sufficiently small amplitude. Thus every vertex is proportional to \(\prod_{z\in Z}(k-z)\) for some \(d-1\) grid points \(Z\). All such products of constant weak sign on the grid were enumerated.

For each \(2\le d\le14\), put \(M=\lfloor10^5\sqrt d\rfloor/10^5\). For each crossing target \(t=p\) or \(t=1-p\), the exact check found, on each subdivision interval, a common feasible rational \(\lambda\) for which all Bernstein coefficients of
\[
p(1-p)(M-R'(p))+\lambda(R(p)-t)
\]
are nonnegative at every vertex. This expression is affine in \(q\), so the certificate holds throughout the polytope. At an interior crossing it gives \(0\le R'(p)\le M\le\sqrt d\). Four dyadic leaves sufficed for the diagonal and two for the antidiagonal at every tested degree. Degree one has affine response, necessarily \(R(p)=p\) by the endpoints; degree zero has no interior crossing; degree 15 is covered by the covariance bound.

**Five triples and beyond.** For one through five labeled triples, the numbers of monotone degree-at-most-seven tables were respectively `5, 70, 257, 626, 1237`. The five-triple tables had 51 distinct responses. On \([3/8,2/5]\), none bracketed a diagonal crossing and three bracketed an antidiagonal crossing. The best minimum derivative Bernstein coefficient among those three was \(5508/3125<8/3\), attained by \(R(p)=9p^2-16p^3+9p^4-p^6\).

A further exact enumeration showed that **even with arbitrarily many triples, a monotone table of degree at most seven has at most three essential blocks**. Indeed, in a counterexample with the fewest essential blocks, slicing at counts \(0,1,2,3\) of one essential block gives four nested tables \(A,B,C,D\), each with at most three essential blocks by minimality. All full-support slice templates were enumerated: `2, 3, 62, 60` at arities zero through three. When adjoining each slice, the search enumerated every overlap with previously used labels, assigning fresh labels in introduction order. It imposed nesting and the degree bounds \(7,6,5,4\) on \(A,\ B-A,\ C-2B+A,\ D-3C+3B-A\), respectively. These are precisely the Newton coefficients in the sliced coordinate. No accepted chain used four essential blocks in total.

**Lean status.** The attempted formalization of the covariance bound did not compile: Lean rejected an unnecessary `generalizing g`, and the derivative step failed to identify the pointwise subtraction and simplify the product-rule result. No crossing theorem was verified in Lean. The following algebraic helper was accepted without a diagnostic in that submission:

```lean
private theorem block_sq_step {w m z t b : ℝ} (hw : 0 < w) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (ht : w * t^2 ≤ m * z) :
    w * (t + b)^2 ≤ (m + 1) * (z + w * b^2) := by
  rcases eq_or_lt_of_le hm with he | hp
  · have hm0 : m = 0 := he.symm
    subst m
    have ht0 : t = 0 := by
      by_contra hn
      have hh := mul_pos hw (sq_pos_of_ne_zero hn)
      nlinarith only [hh, ht]
    subst t
    nlinarith only [hz]
  · by_contra! bad
    have hbad := mul_lt_mul_of_pos_left bad hp
    have hgood := mul_le_mul_of_nonneg_left ht (show 0 ≤ m + 1 by linarith)
    have hrem := mul_nonneg hw.le (sq_nonneg (t - m * b))
    nlinarith only [hbad, hgood, hrem]
```

These exclusions rule out the specified crossing witnesses; they do not bound `singletonSum` for arbitrary Boolean functions or decide `P`.
