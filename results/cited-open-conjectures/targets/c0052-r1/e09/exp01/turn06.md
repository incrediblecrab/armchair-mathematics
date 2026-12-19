REPORT:

The pre-insertion separator hypothesis passed every requested test. At every tested root \(\rho\) of \(P_i\), **every nonzero predecessor contribution had strictly negative residue** \(C(\rho)/P_i'(\rho)\). No common root or unresolved sign remained. This supports the proposed separator; it does not prove the conjecture or give a counterexample.

| Prefixes tested | Simple negative anchor roots | Strictly interlacing adjacent-row pairs | Row \(i-1\) contributions tested | Strictly negative row \(i-1\) residues |
|---|---:|---:|---:|---:|
| All 131,071 compositions of sizes 1–17 | 4,383,630 | 961,196 | 873,816 | 3,378,744 |
| Eight specified large prefixes \((r,1^k)\) | 196,894 | 1,540 | 1,536 | 195,350 |

For the small prefixes, signed remainder chains gave index \(+\deg P_i\) for \(P_{i+1}/P_i\) and \(-\deg P_i\) for \(C_{i-1}/P_i\) whenever the respective numerator was present. The first sign becomes negative for the actual upper contribution because it contains the factor \(\rho<0\). For the large prefixes, exact rational brackets certified the signs of \(P_{i+1}\) and \(-\operatorname{rem}(C_{i-1},P_i)\): each had a zero in every gap between anchor brackets, exhausting its degree. Thus the lower contribution was tested without assuming its nominal degree or ignoring possible common roots.

**Rebuildable check:** for prefix \((8)\), \(i=1\), the anchor is \(P_1=20(t+1)(t^2+19t+1)\). The contribution from row zero has ascending coefficients \((72,2508,6720,2508,72)\); its remainder modulo \(P_1\) is \(12(-83-1577t-1340t^2)\). The signed index is \(-3\), with constant gcd, certifying all three residues are negative. The actual row for \((8,2)\) has coefficients \((132,7748,23840,7748,132)\) and four distinct negative zeros.
