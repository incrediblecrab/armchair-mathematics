REPORT:

**The size-12 hypothesis passes for every positive integer \(k\).** Of the \(77^2=5{,}929\) ordered pairs \((\mu,\lambda)\), 3,311 vanish by dominance. All 2,618 remaining pairs have normalized Schur coefficients in \(\mathbb Z_{\ge0}[q]\). There is no size-12 counterexample.

| Exact certificate entries | Positive | Zero | Negative |
|---|---:|---:|---:|
| Direct coefficients, \(1\le k\le A\), through degree \(\lfloor(A+kB-12)/2\rfloor\) by reciprocity | 9,172,807 | 614,517 | 0 |
| Fixed-remainder forward differences, \(k>A\) | 14,206,565 | 1,494,715 | 0 |
| Variable-remainder forward differences, \(k>A\) | 4,236,531 | 553,527 | 0 |

Here \(A=\sum_c\operatorname{arm}(c)\) and \(B=\sum_c(\operatorname{leg}(c)+1)\). Reconstruction from (2.1) and (1.1) at \(t=q^{67}\) gave 935,632 nonzero bidegree entries across the Schur numerators \(N=[s_\lambda]J_\mu\); the largest absolute entry was 377,400. As a reproducible interior check,
\[
[q^{20}s_{(3,3,2,2,2)}]\,
\frac{J_{(4,3,2,2,1)}(x;q,q^2)}{(1-q)^{12}}
=1{,}744{,}149.
\]

The difference tables certify **all** \(k>A\), not just the sampled values. Writing \(d=mk+r\), the coefficient is \(\sum_{i+kj\le d}N_{ij}\binom{d-i-kj+11}{11}\). For each \(m\), the contributing indices are fixed on each remainder region: either \(r<A\) is fixed and \(k=A+1+y\), or \(r=A+x\) and \(k=A+1+x+y\). The sum is therefore a polynomial of total degree at most 11 on each region. Its forward differences through that order are its binomial-basis coefficients; every one was nonnegative.

Together with the reported checks through size 11, this places any counterexample at **size at least 13**. The evidence favors positivity but does not settle the unrestricted conjecture.
