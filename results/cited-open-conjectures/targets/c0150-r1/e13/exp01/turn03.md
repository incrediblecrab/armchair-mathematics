REPORT:

**No counterexample exists within the tested family.** The stable principal specialization distinguishes any two nonisomorphic trees whose centroid branches all have at most six vertices, with arbitrary multiplicities of all 37 rooted branch types. The computation covers every order \(n\ge24\); the supplied exhaustion covers \(n\le23\). Different orders cannot collide because the pole order at \(q=1\) recovers \(n\). This does not settle Conjecture 2.11 for unrestricted trees.

Starting with the equal-order constraint \(\sum_U |U|d_U=0\), I imposed successive coefficients of \(\sum_U d_U\log R_U(t)\) over \(\mathbb Q\). The nullities for \(k=0,\ldots,10\) were
\[
36,\ 35,\ 34,\ 33,\ 30,\ 26,\ 19,\ 10,\ 4,\ 1,\ 0.
\]
Thus every nonzero inventory difference has a first discrepancy \(C_k\) by \(k=10\). For \(n\ge24\), \(r=n-k>6\), so all branch coefficients are regular at \(\Phi_r\). In the difference of the root polynomials, terms above degree \(r\) cancel, and terms below degree \(r\) have no \(\Phi_r\)-pole after specialization. A collision therefore requires \(D_kC_k\equiv0\pmod{\Phi_r}\) despite \(C_k\ne0\).

Exact cyclotomic reduction left just five cases:

| First discrepancy \(k\) | Tree order \(n\) | Pole order parameter \(r\) | Extra kernel dimension modulo \(\Phi_r\) | Free-coordinate multisets within one side’s budget |
|---:|---:|---:|---:|---:|
| 6 | 24 | 18 | 1 | 5,781 |
| 7 | 25 | 18 | 3 | 2,380 |
| 7 | 27 | 20 | 1 | 1,376 |
| 7 | 31 | 24 | 1 | 4,369 |
| 7 | 37 | 30 | 1 | 12,387 |

**None of the five admits a feasible integer difference.** For each case, I expressed the pivot multiplicities in terms of the free coordinates and enumerated every free-coordinate multiset of mass at most \(n-1\). Two sides can yield integral pivot differences only if their pivot numerators agree modulo the respective denominators. In every case, **zero** pairs satisfying those congruences had different exact \(k\)th log coefficients. Adding common branches cannot change that difference, so this family is exhausted as a source of counterexamples.
