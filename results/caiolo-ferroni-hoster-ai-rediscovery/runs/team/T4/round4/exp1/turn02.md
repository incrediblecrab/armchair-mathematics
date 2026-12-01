REPORT:

**H1 is exhausted: no counterexample.** The 4-, 5-, and 6-point ternary patches each have two affine-equivalence classes. The size bound leaves 18 unordered patch pairs. All 864 choices of pair and \(g\in\mathrm{GL}_2(3)\) reduce by symmetry to 39 representatives, yielding 39 distinct dual Chow polynomials. Every polynomial of degree \(D\) had square-free degree \(D\) and Sturm variations \((D,0,0)\) at \((-\infty,0,+\infty)\): **all zeros are simple and strictly negative**.

I enumerated the dual flats by the coloop-free complement test and computed \(H^*_{N^*}\) using Propositions 4.6–4.7. There is also a common root certificate at each ground-set size. Writing \(H^*(x)=(1+x)^D G(x/(1+x)^2)\), every \(G\) alternates sign from \(0\) through the listed cuts to \(-\infty\).

| Points | Degree \(D\) | Distinct \(H^*\) | Common cuts for \(G\), starting nearest 0 |
|---:|---:|---:|---|
| 12 | 7 | 7 | \(-1/128,\ -1/8\) |
| 13 | 8 | 9 | \(-1/256,\ -1/8,\ -1/2\) |
| 14 | 9 | 15 | \(-1/512,\ -1/16,\ -1/4\) |
| 15 | 10 | 8 | \(-1/1024,\ -1/32,\ -1/4,\ -1\) |

Twisting changed \(H^*\) for **all 18 patch pairs**, but no two configurations with identical line- and plane-size histograms had different \(H^*\). The largest within-pair ratio of \(H^*(1)\) was \(1309217/1266065\), for \(A=B=\{(0,0),(0,1),(0,2),(1,0)\}\). With the identity matching, the first four ascending coefficients were \((141,21255,291002,953667)\); swapping the two affine coordinates gave \((145,21999,301002,986071)\). In each case the final four coefficients are the reverse of the first four. The swap removed the unique seven-point plane and introduced two six-point planes without changing the line sizes.

The direction matching affects the polynomial, but not enough to defeat even a common root separation. This rules out the specified H1 family and supports, without proving, Conjecture 7.3.
