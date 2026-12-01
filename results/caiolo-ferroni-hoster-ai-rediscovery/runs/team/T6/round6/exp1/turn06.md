REPORT:

**H1 is ruled out for \(15\le n\le24\).** For every simple rank-three matroid \(N\) in this range, regardless of its line sizes, \(H^*_{L(N^*)}\) has exactly \(n-4\) distinct negative zeros. This supports Conjecture 7.3 but does not settle it outside this class.

I computed the uniform \(\Gamma\)-polynomial \(U\) and each single-line correction \(C_m\) by exact flat recursion. The fractional pair-budget bound certified none of the 75 Eulerian separator signs. Enforcing integer line counts changed the result: **all 75 signs and all 10 leading coefficients were strictly positive**, even over the 10,033,780 formal histograms allowed by the pair budget alone. Algebraic signs were certified by rational root isolation. Thus, writing \(e_i\) and \(s_i\) for the Eulerian and matroidal \(\Gamma\)-root magnitudes in increasing order,
\[
e_1<s_1<e_2<s_2<\cdots<e_g<s_g,\qquad g=\lfloor(n-4)/2\rfloor.
\]
Each \(\Gamma\)-zero lifts to two negative reciprocal \(H^*\)-zeros, with one additional zero at \(-1\) when \(n-4\) is odd.

Conditioning the integer knapsack on a longest line gave **sharp, realizable minima**. At each \(n\), the same histogram attained every signed separator minimum and the leading-coefficient minimum. Here \(R_{\min}=\min_i S_i(\Gamma)/S_i(U)\); the displayed floors are exact.

| Class | Extremal long lines, by size | \(\lfloor10^9R_{\min}\rfloor\), \(n=15\) | \(\lfloor10^9R_{\min}\rfloor\), \(n=24\) | Minimum leading coefficient, \(n=24\) |
|---|---|---:|---:|---:|
| Unrestricted | One \(n-2\), one 3 | 163,524,937 | 94,770,066 | 574,648,726,482,195,275 |
| At least three distinct sizes \(m\ge3\) | One \(n-4\), one 4, three 3 | 483,743,045 | 290,456,475 | 1,113,292,154,445,608,049 |

The margins decreased at every successive \(n\), but requiring three distinct long-line sizes left **more** margin, not less. To realize the second row, take an \((n-4)\)-point line with distinct points \(u,v,w,z\), four outside points \(a,b,c,d\), and additional lines \(uabc,vda,wdb,zdc\); fill uncovered pairs with two-point lines. For the first row, join the two outside points to one point of the long line in a triple. I rebuilt both families from the dual rank oracle at every \(n\); their exact polynomials matched the histogram computation, and their \(\Gamma\)-Sturm variations at \((-\infty,0,+\infty)\) were \((g,0,0)\).
