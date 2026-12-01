REPORT:

**No F8 counterexample.** For the binary 12-point circuit with a 192-dimensional kernel, **every** vertical projective configuration gives a dual Chow polynomial with 202 distinct negative zeros. With either 16-point evaluation seed as the base and the same kernel, every vertical configuration gives 199 distinct negative zeros.

The bounds below cover arbitrary subsets of the vertical projective geometry, not just the tested subspace differences, disjoint subspaces, and evaluation fibers. The last column bounds the change from the empty-decoration polynomial at each sign witness, relative to its absolute value there. A bound below 1 preserves the sign.

| Binary base | Kernel dimension | Distinct negative zeros | Relative change at most |
|---|---:|---:|---:|
| 12-point circuit | 4 (192 nonvertical points) | 14 | 1058/10⁶ |
| 12-point circuit | 12 | 22 | 1130/10⁶ |
| 12-point circuit | 192 | 202 | 2843/10⁶ |
| 13-point circuit (projected rank 12) | 192 | 203 | 1546/10⁶ |
| Evaluation seed, \(Q=y_1y_4\) | 192 | 199 | 26273/10⁶ |
| Evaluation seed, \(Q=y_2y_3\) | 192 | 199 | 23812/10⁶ |

**Exact matched pair.** Take all binary fibers over a 5-point circuit with kernel dimension 8, and decorate vertically with the 16 evaluations specified in F8. Both matroids have rank 12 and 1,296 points. Writing \(H^*(x)=\sum_{i=0}^5\gamma_i x^i(1+x)^{11-2i}\), the exact polynomials are:

```text
Q=y1y4: γ = (4092776854346303424, 121131258039937440638, 966925495518064180510,
             2461900427522510164054, 1867308132349854059684, 289560670394531429850)
Q=y2y3: γ = (4092776854573844416, 121131258053388418686, 966925495712094680430,
             2461900428198435231470, 1867308133011178265532, 289560670568230383918)
```

For **each** polynomial, direct Sturm computation gave `(square-free degree, negative roots, positive roots) = (11, 11, 0)`. Thus the change in vertical flags changes the polynomial but produces no root deficit.

**Why the all-decoration test works.** Let \(E_n\) denote the exact empty-decoration polynomial for the fixed base and kernel dimension \(n\). Separating vertical from nonvertical flats in Propositions 4.6–4.7 gives
\[
H_D^*(x)=E_k(x)+\sum_{0\ne J\in L(D)}F^*_{D|J}(x)\,E_{k-\operatorname{rk}J}(x).
\]
There are at most \({k\brack j}_q\) vertical flats of rank \(j\). By the deletion formula and gamma-positivity, each gamma coefficient of \(F^*_{D|J}\) is bounded above by its counterpart for the full rank-\(j\) projective geometry. These bounds preserved alternating signs at exact rational witnesses in the table. The sign changes in \((-1,0)\), their reciprocals, and the forced root \(-1\) in odd degree account for the full degree.

The same all-decoration test in the gamma basis succeeded for **all 288** combinations of \(q\in\{2,3,4,5,8,16,64,256\}\), circuit rank in \(\{2,3,4,7,11,12\}\), and kernel dimension in \(\{3,4,8,12,16,24\}\). F8 is ruled out at these parameters and looks unpromising as a counterexample mechanism. The evidence supports Conjecture 7.3 but does not prove it in general.
