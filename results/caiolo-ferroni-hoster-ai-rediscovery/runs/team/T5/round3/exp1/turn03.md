REPORT:

**H1 is ruled out for every prime power \(q\).** Both marked Vámos parallel connections \(P_j\) and both 2-sums \(D_j=P_j\setminus p\), \(j=2,3\), have seven simple negative dual Chow zeros. The affine root clustering does not cause a collision: uniformly in \(q\), the only zero in \((-3/2,-2/3)\) is \(-1\). This supports Conjecture 7.3 without settling it.

**Exact root certificate.** Write \(H^*(x)=(1+x)^7G(q,x/(1+x)^2)\). For all four families, the exact signs of \(G\) at
\[
t=-6,\quad -3/4,\quad -11/100,\quad 0
\]
are respectively \(-,+,-,+\), including at \(q=2\). Thus each intervening interval contains exactly one simple gamma zero. Each gives two negative reciprocal zeros of \(H^*\); the seventh is \(-1\).

The symbolic cubic discriminants independently give the sign chart **positive throughout \([3,\infty)\)**. All four have degree 40 in \(q\). After substituting \(q=3+y\), the smallest monomial coefficient of the discriminant is \(2629854248448\) for both mark-2 families and \(2882136210688\) for both mark-3 families. The cubic leading coefficients have strictly positive shifted coefficients as well, so there are no degree drops.

**Exact polynomials.** Let \(g_i=[t^i]G\). For \(q\ge3\),
\[
g_0(P_j)=30\prod_{k=1}^4(q^k-1),\qquad
g_0(P_j)-g_0(D_j)=(15-j)q^6.
\]
Each table entry lists coefficients in **ascending powers of \(q\)**. In particular, deletion changes terms only through degree six, leaving the degree-ten limit of \(q^{-10}G\) unchanged for each mark.

| \(j\) | \(i\) | \(g_i(P_j)\) | \(g_i(P_j)-g_i(D_j)\) |
|---|---|---|---|
| 2 | 1 | `195,-393,-195,426,198,588,-654,-426,-393,-195,942` | `0,0,74,209,283,209,291` |
| 2 | 2 | `-593,590,923,789,-1339,-2855,-2723,-255,2706,2799,2624` | `0,374,988,1612,1852,1238,684` |
| 2 | 3 | `-52,618,-182,-1442,-2714,-2224,820,2728,4314,2892,648` | `36,480,960,1140,1140,660,144` |
| 3 | 1 | `203,-405,-203,434,202,608,-666,-434,-405,-203,958` | `0,0,68,192,260,192,264` |
| 3 | 2 | `-607,596,947,827,-1383,-2937,-2866,-330,2712,2838,2696` | `0,343,900,1463,1677,1120,618` |
| 3 | 3 | `-60,648,-190,-1514,-2880,-2420,716,2712,4394,2970,672` | `33,434,868,1033,1033,599,132` |

At \(q=2\) the \(P_j\) formulas still apply. Treating binary lines through \(p\) separately gives the actual 2-sum gamma tuples
\[
D_2:(8618,653149,4293125,3378160),\qquad
D_3:(8682,664933,4387391,3459835).
\]

I applied Propositions 4.6–4.7 to the exact Vámos flats paired with affine rank and origin-incidence types. Interpolation was exact, not a fit: an affine incidence from rank \(b\) down to \(c\) has multiplicity of degree at most \(\binom b2-\binom c2\) in \(q\). This telescopes along every flag to at most \(\binom52=10\), so 11 evaluations of the incidence formulas determine each row. The parallel-connection and deletion–contraction characteristic-polynomial identities also checked in every evaluation.
