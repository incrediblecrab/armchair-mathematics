REPORT:

**No counterexample in H3.** All 56 symmetry-inequivalent placements gave distinct dual Chow polynomials, and every one had only simple, strictly negative zeros. This exhausts the specified grid: 36 unequal-length placements and 20 equal-length placements.

I computed \(H^*\) by the binomially weighted flat-type recursions in Propositions 4.6–4.7. For every case, the resulting \(\Gamma\) was square-free of degree \(d=\lfloor(\operatorname{rk}M-1)/2\rfloor\), and its exact Sturm variation counts were
\[
(V(-\infty),V(0),V(+\infty))=(d,0,0).
\]
For \(d=2,3,4,5,6,7,8\), the respective case counts were \(5,11,12,11,6,6,5\). Thus every \(\Gamma\)-zero \(t\) was strictly negative. Each gives two distinct negative reciprocal zeros of \(H^*\) through \(x/(1+x)^2=t\); the only remaining zero, when \(\deg H^*\) is odd, is a single \(-1\).

**Swapping the long classes changed the polynomial, not the root count.** In coordinate order \(A_1,A_2,B_1,B_2,C_1,C_2,D_1,D_2\), the following are exact degree-11 examples, written as \(H^*(x)=\sum_{k=0}^{5}c_k(x^k+x^{11-k})\):

| Multiplicity vector | \((c_0,c_1,c_2,c_3,c_4,c_5)\) |
|---|---|
| \((2,1,1,1,8,1,1,1)\) | \((236,646101,60896994,1134593574,6817729761,16087029732)\) |
| \((8,1,1,1,2,1,1,1)\) | \((230,625866,59001901,1099963863,6612820564,15607418542)\) |

Even the weakest normalized Newton inequality was strict. Writing \(b_j=\gamma_j/\binom dj\), the grid minimum of \(b_j^2/(b_{j-1}b_{j+1})\) was
\[
\frac{31126175762926842131991819887007}{16592346824986641460687271621468}>1,
\]
at \(j=6\) for \(m=(8,1,8,1,1,1,1,1)\). Inequivalent placement mattered in every length group, but none produced the proposed failure. This supports Conjecture 7.3 on the tested grid, not for arbitrary series lengths or matroids.
