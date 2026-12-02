REPORT:

No counterexample. **All 34 tested marked-branch configurations have \(r-1\) distinct negative zeros for every prime power \(q\)**, not just for \(q=2,3,5\). Concurrency changes the polynomial and usually narrows the closest root gap, but it does not cause a collision in these families. This supports Conjecture 7.3 without proving it for arbitrary matroids or arbitrary branch repetitions.

**Scope.** I tested both mark arrangements for all ten unordered triples of branch dimensions in \(\{1,2,3\}\), and for seven repetition patterns:
\[
(11|1|1),\ (11|11|1),\ (11|11|11),\ (11111|1|1),\
(22|2|2),\ (33|3|3),\ (33|11|2).
\]
Bars separate the three marks; each digit is the dimension of a separate branch. The ranks range from 6 to 15.

**Literal check.** For \(q=2\) and dimensions \((1,1,1)\), I enumerated flats directly from the 19 binary columns and checked the predicted upper-flat multiplicities at every flat. The exact results were:

| Marks | Flat counts, ranks 0–6 | \(H^*\) coefficients, ascending |
|---|---|---|
| Concurrent | \(1,19,121,308,275,47,1\) | \(512,11152,41772,41772,11152,512\) |
| Independent | \(1,19,121,308,283,47,1\) | \(512,11168,41864,41864,11168,512\) |

Thus the predicted incidence effect is real: concurrency removes eight rank-four flats. Both square-free Sturm triples \((\deg,V(-\infty),V(0))\) are \((5,5,0)\). More generally, for this one-dimensional triple, the exact difference in gamma polynomials is
\[
\Gamma_{\rm ind}(z)-\Gamma_{\rm con}(z)=q^4z+q^2(2q^2+3)z^2.
\]

**Certificate for all field sizes.** I computed \(BH^*=R\) with \(R_{st}=(-x)^d\) and \(B_{st}=(-1)^d(1+x+\cdots+x^d)\), using the graph-extension multiplicities in the hypothesis. For branch dimensions \(n_i\), every coefficient of \(\Gamma\) has \(q\)-degree at most
\[
D=3+\sum_i\left(3n_i+\binom{n_i}{2}\right).
\]
The three contributions bound the degrees from choosing the trace flag, extending the graph maps, and choosing the projected flags. I interpolated each coefficient at \(D+1\) primes and checked it at another prime.

After removing the common \(q\)-factor of the coefficients, let \(p(z)\) be the resulting gamma polynomial and \(e\) its maximum coefficient degree in \(q\). For **all 138 leading principal minors** of the Bézout matrices of \(p,p'\) across the 34 configurations, the order-\(k\) minor was positive at \(q=2\) and had nonnegative forward differences there through its degree bound \(2ke\). Its Newton expansion therefore certifies positivity at every integer \(q\ge2\). The Bézout matrices are positive definite, so the gamma roots are simple and real. At prime powers they are strictly negative by gamma-positivity and the nonzero constant coefficient. Each lifts to two distinct negative reciprocal roots of \(H^*\); the remaining root, when present, is \(-1\).

At \(q=2,3,5\), direct Sturm counts also gave \((r-1,r-1,0)\) for all 102 polynomials. Of the 51 paired comparisons, concurrency strictly narrowed the minimum adjacent root-magnitude ratio in 47, widened it in two, and left two comparisons unresolved at the isolation precision used. **Changing the field size cannot produce a counterexample in any of these 34 configurations.**
