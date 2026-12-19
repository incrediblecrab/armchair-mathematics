REPORT:

**No counterexample was found.** The maximal-atom search rules out both ternary constructions for every proposed exponent. It also rules out the binary construction through \(q=32\). Only the binary case \(q\ge64\) remains open within this hypothesis.

| Construction | Exact result |
|---|---|
| \(U\,M(U)\) in \(C_q^3\oplus C_2\) | At \(q=4\), all 5,505,024 automorphisms gave \(1290\le N_{12}\le11463\) on 22 terms. Exactly 18 attained the minimum, independently checked for one minimizer by indexed-subset recurrence. At \(q=8,16,32\), every automorphism gave \(N_{3q}>0\). |
| \(U\,M(U)\) in \(C_q^4\oplus C_3\) | At \(q=9\), all 84,593,294,766,789,120 pairs of long block and short output row were eliminated, for all 162 completions per pair. For every \(q\ge27\), a scaled certificate from modulus 9 eliminates every automorphism. |
| \(U\,M(U)\,g\,(-g)\) in \(C_q^4\) | At \(q=9\), the minimum indexed count of 36-term zero sums **using only basis terms** was 718,500,787,200 over all 22,272 invertible sign matrices. Multiplying the selected multiplicities by \(q/9\) gives a \(4q\)-term zero sum at every higher ternary exponent, independently of \(g\). |

For the mixed groups, \(D=kq-1\) and the tested length is exactly \(kq+D-1=2kq-2\), with \(k=3,4\) respectively. The forced-residue search could certify either a \(kq\)-term zero sum or a \(q\)-term one: the latter also forces the target. Indeed, while the disjoint zero sums found total at most \((k-1)q\), Lemma 2.1 on \((k+1)q-2\) unused terms supplies another of length \(jq\), \(1\le j\le k\). Starting with \(j=1\), the only packet lists reachable without a subcollection totaling \(k\) are \(1,11\) for \(k=3\), and \(1,11,12,111\) for \(k=4\), writing packet sizes in units of \(q\).

The remaining binary search space is explicit: exactly **73,728 of 11,544,872,091,648** invertible long blocks \(A\bmod32\) have no \(y\in\{0,\ldots,31\}^3\) satisfying
\[
\sum_i y_i+\sum_i[-(Ay)_i]_{32}\in\{32,96\}.
\]
Every other block supplies a witness that scales by \(q/32\) at \(q\ge64\), killing the short coordinate because the scale is even. The 73,728 exceptions are **not counterexamples**: every completion at \(q=32\) itself has a 96-term zero sum. Only their higher lifts escape this certificate. The evidence is therefore unfavorable to this construction, not a proof of the conjecture.
