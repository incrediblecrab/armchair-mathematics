REPORT:

**H3 is excluded for every integer \(m\ge4\).** With either adjacent or disjoint marked edges, the rank-nine elongation has **eight distinct, strictly negative dual Chow zeros**. The disjoint placement increases every gamma coefficient, but the four gamma roots stay in the same four disjoint intervals for both families. This supports Conjecture 7.3 without settling it in general.

I counted flags of flats by the subset of the ten unmarked edges and the two bundle occupancies, weighting nested label choices by binomial coefficients. Applying Theorem 4.9 gives the following exact polynomials. Write
\[
H_m^*(x)=(1+x)^8G_m\!\left(\frac{x}{(1+x)^2}\right),
\qquad G_m(t)=\sum_{k=0}^4\binom{m-4}{k}P_k(t).
\]
Each row gives the coefficients of \(P_k\) in ascending powers of \(t\).

| Placement | \(k\) | \(1\) | \(t\) | \(t^2\) | \(t^3\) | \(t^4\) |
|---|---:|---:|---:|---:|---:|---:|
| Adjacent | 0 | 68853 | 19745203 | 324156229 | 720223910 | 130801225 |
| Adjacent | 1 | 97098 | 26546316 | 426483668 | 933751615 | 167649860 |
| Adjacent | 2 | 78531 | 20658363 | 326408347 | 706773669 | 125822922 |
| Adjacent | 3 | 34044 | 8678804 | 135334389 | 290522249 | 51381865 |
| Adjacent | 4 | 6144 | 1526720 | 23556288 | 50220800 | 8835904 |
| Disjoint | 0 | 71835 | 20606489 | 338212569 | 751155677 | 136360761 |
| Disjoint | 1 | 102630 | 28066103 | 450761410 | 986448906 | 177026484 |
| Disjoint | 2 | 84010 | 22104753 | 349131411 | 755573877 | 134438222 |
| Disjoint | 3 | 36834 | 9391200 | 146374381 | 314027457 | 55505241 |
| Disjoint | 4 | 6720 | 1669632 | 25745536 | 54848256 | 9643392 |

Five evaluations suffice: the last flat of graphic nullity below three uses at most four marked labels in total. Every later flat takes each bundle whole or not at all. Thus each flag type contributes a polynomial of degree at most four in \(m\), and the types are stable for \(m\ge4\). Direct flag counts at \(m=9\) agreed with both interpolations from \(m=4,\ldots,8\).

**Exact root certificate.** Every one of the ten rows has opposite endpoint signs on each interval below, with the indicated orientation:
\[
(-21/4,-5):(+,-),\quad
(-7/16,-2/5):(-,+),\quad
(-3/40,-1/15):(+,-),\quad
(-1/225,-1/275):(-,+).
\]
The Newton weights are nonnegative and the first is \(1\), so all four strict sign changes persist for every integer \(m\ge4\). They account for the entire quartic. Independently, the symbolic Sturm sequences had degrees \(4,3,2,1,0\) and variations \(4\) at \(-\infty\) and \(0\) at \(0\); exact parameter-root isolation found no exceptional \(m\ge4\). Each negative gamma root \(t\) gives two distinct negative reciprocal solutions of \(t(1+x)^2=x\), accounting for all eight zeros of \(H_m^*\).
