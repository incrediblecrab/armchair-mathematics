REPORT:

**No counterexample occurs in the specified leaf-bundle family.** All 114,682 comparisons gave unequal stable principal specializations at \(q=3\) modulo \(998244353\).

| Base order \(b\) | Bases with eligible pairs / all bases | \(k\) | Distinct site-type pairs | Comparisons | Product of squared differences mod \(998244353\) |
|---:|---:|:---:|---:|---:|---:|
| 10 | 100 / 106 | 11–30 | 397 | 7,940 | 559066063 |
| 11 | 230 / 235 | 10–30 | 1,234 | 25,914 | 958731612 |
| 12 | 547 / 551 | 9–30 | 3,674 | 80,828 | 19336429 |

For a root of color \(c\), each new leaf contributes \((1-q)^{-1}-q^c\), so the tested value was \(L\!\left(P_u(z)((1-q)^{-1}-z)^k\right)\). I computed the rooted polynomials both by marked edge-subset inclusion–exclusion and by the rooted recurrence; they agreed at every site. Every denominator \(1-3^s\) for \(1\le s\le42\) is invertible modulo the prime, so each nonzero product certifies that **every** rational-function difference it contains is nonzero.

All 5,305 eligible site-type pairs agreed at \(M(0)\) and differed already at \(M(1)\). No tested bundle size canceled that difference in the full sum. This rules out the hypothesis within its stated bounds; it does not settle Conjecture 2.11.
