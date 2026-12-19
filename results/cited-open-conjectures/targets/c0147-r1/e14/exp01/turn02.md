REPORT:

**Every partition \(\mu\vdash13\) passes for every positive integer \(k\).** Of the 10,201 ordered pairs \((\mu,\lambda)\), 5,762 vanish by dominance. All 4,439 remaining pairs have normalized Schur coefficients in \(\mathbb Z_{\ge0}[q]\).

I reconstructed \(N_{\mu,\lambda}=[s_\lambda]J_\mu\) by Gram–Schmidt from (2.1), followed by the hook product (1.1). At \(t=q^{79}\), the degrees \(i+79j\) distinguish all numerator bidegrees because \(i\le A=\sum_c\operatorname{arm}(c)\le78\). The two-prime signed reconstruction gave 2,031,554 nonzero integer coefficients, the largest of absolute value 1,762,333.

| Exact check | Negative | Zero | Positive |
|---|---:|---:|---:|
| Direct coefficients through the reciprocal midpoint, \(1\le k\le A\) | 0 | 1,286,379 | 22,555,096 |
| Fixed-remainder forward differences, \(k>A\) | 0 | 3,143,747 | 33,462,732 |
| Variable-remainder forward differences, \(k>A\) | 0 | 1,102,165 | 9,406,606 |

The last two rows certify **all** \(k>A\), not just sampled values. Writing \(d=mk+r\), the regions \(r<A\) and \(r\ge A\) keep the contributing numerator terms fixed. In each region the coefficient is a polynomial of total degree at most 12 in the nonnegative region parameters. Its forward differences through order 12 are its binomial-basis coefficients; their nonnegativity proves nonnegativity throughout the region.

One reproducible interior value is
\[
[q^{20}s_{(3,3,3,2,2)}]\,
\frac{J_{(4,3,3,2,1)}(x;q,q^2)}{(1-q)^{13}}
=6{,}903{,}760.
\]

Together with the reported checks through size 12, this rules out every counterexample of size below 14. The evidence favors Haglund’s conjecture but does not settle it in larger sizes.
