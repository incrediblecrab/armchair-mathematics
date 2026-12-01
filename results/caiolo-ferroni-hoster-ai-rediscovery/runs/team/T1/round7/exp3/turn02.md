REPORT:

**No counterexample exists in H3.** All \(720\) permutations at each of \(i=2,3,4\) give dual Chow polynomials with exactly \(r-1\) **simple, strictly negative** zeros. At each rank, every gamma polynomial also shares the same rational separators. Thus no pair in this family challenges the common-cut strategy.

| \(i\) | Rank | Distinct \(H^*\) | Square-free Sturm variations at \((-\infty,0,+\infty)\) | Common cuts for \(G\), starting from \(0\) |
|---:|---:|---:|---|---|
| 2 | 7 | 93 | \((3,0,0)\) | \(-1/5,-1\) |
| 3 | 8 | 92 | \((3,0,0)\) | \(-1/9,-1/2\) |
| 4 | 9 | 89 | \((4,0,0)\) | \(-1/16,-1/3,-1\) |

The cuts give an exact sign certificate across all permutations. At the \(j\)-th listed cut \(-a/b\), starting with \(j=1\), the minima of \((-1)^j b^{\deg G}G(-a/b)\) were respectively **\((145442,125918)\)**, **\((701781,1435265)\)**, and **\((62334487,11268308,9941718)\)**. Every \(G\) had positive constant and leading coefficients, so the cuts isolate one negative root in each gap, including the two end gaps. In \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\), each such root gives two distinct negative reciprocal roots; rank 8 has one additional root at \(-1\).

I computed graphic ranks on all \(2^{15}\) labelled edge subsets, extracted flats by single-edge rank increases, and computed \(H^*\) by the lower-interval recurrence. Rail exchange and simultaneous dihedral relabelling preserving the rungs reduced the full search to 93 permutation orbits. The 39 labelled pilots covered only 30 of them: the stratum with no loop rungs and three preserved adjacencies alone produced 20 distinct rank-7 polynomials. Independent flag inversion agreed for the identity permutation at all three ranks; for example, at \(i=4\) it gave
\[
G(t)=2068+643714t+10923443t^2+24803197t^3+4579682t^4.
\]
Changing the quotient substantially changes the polynomial, but never destroys separation here. This supports Conjecture 7.3 without settling it beyond this family.
