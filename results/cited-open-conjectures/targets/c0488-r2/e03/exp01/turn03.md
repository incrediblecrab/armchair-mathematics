REPORT:

**No counterexample occurs in the three-orbit family.** At \(r=11\), every cubic kernel large enough to contain 11 independent cubics has a positive-dimensional base locus. At \(r=10\), exactly 89 normalized cases have a finite base locus, and every one consists of the original 39 points. There is no 40th point over \(\overline{\mathbb F}_3\).

The paper’s allowed tuples give \(H'_8(3,4)=37\) from \((1,1,0,1,0)\) and \(H'_7(3,4)=39\) from \((1,1,1,0,0)\). With 35 cubic monomials, the respective evaluation-rank caps are 24 and 25.

The search covered 43 weight classes and 732 normalized Frobenius triples per class. Of the 31,476 cases, 12,702 had rank at most 25. A curve in a single-orbit base locus ruled out 11,832; another 616 had all 39 points in a hyperplane, where a finite cubic intersection has at most \(3^3=27\) points. Exact torus-lattice and Gröbner-basis tests classified the remaining 254:

| Cubic evaluation rank | Positive-dimensional base | Finite base |
|---|---:|---:|
| At most 24 | 60 | 0 |
| 25 | 105 | 89 |

**Reproducible equality case.** Take \(A=(0,1,0,2,6)\) and \(p=[1:1:\zeta:1:1]\), where \(\zeta^3=\zeta+1\) has order 13. The orbit union is
\[
Z=\{[1:t:s:t^2:t^6]:t^{13}=1,\ s^3-s-1=0\}.
\]
Its cubic evaluation rank is 25, so \(W=I(Z)_3\) is the unique 10-dimensional cubic space vanishing on \(Z\). For this case and all 88 other finite cases, the computed quotient lengths on the five first-nonzero-coordinate strata were \((39,0,0,0,0)\). The 39 distinct listed points exhaust that length. This rules out the proposed construction at both thresholds without deciding the general conjecture.
