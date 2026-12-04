REPORT:

**No two-type amplifier exists in the tested catalog.** For the cyclic quintic, every signed assignment of its ten wires to two types, and every nonconstant Boolean partner on at most four inputs fed only the first type, the derivative spectral radius satisfies \(\rho(M)^2<\lambda_{\rm deg}\) at every interior stationary pair. This is an exact finite computational exclusion, not a Lean proof of `answer_P` or `answer_notP`. \(P\) remains unresolved.

**AND with the prescribed wiring.** Write \(c\) for the center bias and, in peripheral block \(i\), let \(u_i=\prod_j x_{ij}\), \(v_i=\prod_j(1-x_{ij})\), and \(w_i=1-u_i-v_i\). The output bias is
\[
F=c+\sum_{i\bmod 3}\bigl[u_i-c(u_i+v_i)\bigr]w_{i+1}.
\]
Putting every peripheral bias at \(p\) and \(c=p^2\) gives
\[
F-p=p(1-p)\bigl[9p^2(1-p)(3p-1)-1\bigr].
\]
The quartic has exactly two interior roots. The maximal support profiles are \((5,0)\) and \((4,1)\), so the degree threshold is \(5\).

| Interior root (approx.) | \(\rho(M)^2\) (approx.) |
|---:|---:|
| 0.592284695766 | 3.713686494114 |
| 0.927555001318 | 1.804148583215 |

The strict comparisons do not rely on these decimals. By symmetry, the absolute peripheral derivative sum is \(a=|9p^2(p-1)(12p^2-11p+1)|\); the absolute center derivative is \(b=|27p^4-54p^3+36p^2-9p+1|\). Rational interval evaluation on each isolating interval gave \(5-2pb>0\) and \((5-2pb)^2>5a^2\). Thus the positive root of \(X^2-aX-2pb\) is below \(\sqrt5\).

**Signed assignments and larger partners.** There are \(4(20^3+2\cdot20)/3=10{,}720\) quintic profiles: four center labels, twenty unordered triples from \(p,1-p,q,1-q\) per block, and cyclic block symmetry. For a partner \(h\) of degree \(d\), let \(q=h(p,\ldots,p)\) denote its multilinear output bias and \(L\) its sum of absolute individual derivatives there. Let \(a,b\) be the quintic’s absolute derivative sums over first- and second-type wires. Then \(M=\left(\begin{smallmatrix}a&b\\L&0\end{smallmatrix}\right)\).

Expanding \(F\), its inclusion-maximal supports are a full block plus two wires of the next, or the center plus two wires from each of those blocks. Input reflections preserve these maximal supports. If \(r\) is the largest first-type count on such a support, the degree threshold is
\[
\lambda_{\rm deg}=\frac{r+\sqrt{r^2+4d(5-r)}}2.
\]
Indeed, each row with first-type count \(j\) gives the positive root of \(X^2-jX-d(5-j)\); that root exceeds \(d\) and increases with \(j\), since \(d<5\).

I enumerated all four-input truth tables, including those with unused inputs. Grouping nonconstant tables by degree and Hamming-layer counts, modulo input and output complementation, gave **200 partner classes**. Layer counts determine \(q(p)\), but not \(L(p)\), so the check retained all tables when bounding \(L\): in each Bernstein coefficient column it took the maximum, over tables in the class, of the sum of absolute individual derivative coefficients.

For each class and quintic profile, dyadic subdivision tested the stationarity polynomial \(F-p\) in the degree-20 Bernstein basis. A leaf was discarded only if coefficient signs excluded stationarity (checking internal endpoints too), or if derivative upper bounds \(A,B,L_*\) certified a rational \(t>0\) with
\[
t^4\le rt^2+d(5-r),\qquad t^2>tA+BL_*.
\]
These inequalities imply \(\rho(M)<t\le\sqrt{\lambda_{\rm deg}}\). The coefficient calculations used exact integers or exactly representable dyadic operations with outward rounding. Across **2,144,000 profile–class pairs**, 4,616,072 leaves excluded stationarity and 2,525,491 certified the spectral inequality; **none remained unresolved**. This sweep includes AND and does not depend on the earlier signed-AND root cache, whose lists were consumed on reuse.

The catalog-independent attempt using variance and fourth-moment bounds left open boxes, including boxes touching \(q=0\). It does not exclude arbitrary partners. The stationary search is exhausted for pure-first-type partners on at most four inputs; it does not settle larger partners or partners receiving both biases.
