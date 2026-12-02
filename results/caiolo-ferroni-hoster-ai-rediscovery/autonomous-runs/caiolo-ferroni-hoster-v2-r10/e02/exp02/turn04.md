REPORT:

**No counterexample among the 64 parameter triples.** Every dual Chow polynomial tested has five distinct negative real zeros. This rules out the proposed grid, not a counterexample to Conjecture 7.3 elsewhere.

The normalized discriminant was smallest at \((a,b,c)=(512,3,512)\), where
\[
G(t)=2023512580+50405531253t+81698316620t^2,\qquad
\frac{g_1^2-4g_0g_2}{g_1^2}
=\frac{1879447295115587431609}{2540717580897159750009}>0.
\]
Increasing \(a\) lowered the ratio in all 48 adjacent grid comparisons; increasing \(b\) or \(c\) had mixed effects.

A single exact sign test certifies the whole grid: \(g_0,g_2>0\) in every case, and \(\max_{a,b,c}4G(-1/2)=-1505\). Thus each \(G\) has one root below \(-1/2\) and another between \(-1/2\) and \(0\). Each gives two distinct negative reciprocal roots of \(H^*(x)=(1+x)^5G(x/(1+x)^2)\); the fifth root is \(-1\).

The Hall-rank flat filter gave \((1,5,15,32,47,39,1)\) profiles by rank. Counting flags below each fixed flat with multiplicities \(\prod_i\binom{w_i}{u_i}\) gave the gamma coefficients via Theorem 4.9. For every triple, an independent inversion of the multiplicity-weighted characteristic kernel from Definitions 2.4, 2.8 and 3.1 agreed at \(x=0,1,-1,2,-2,3\), determining the degree-five polynomial exactly.
