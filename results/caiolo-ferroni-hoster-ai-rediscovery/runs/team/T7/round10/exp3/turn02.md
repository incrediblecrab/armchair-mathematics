REPORT:

**H3 is ruled out.** For both cube-face arrangements and every integer \(k\ge4\), the dual Chow polynomial has **seven distinct negative zeros**. The arrangement changes the polynomial for every \(k>4\), but neither family gives a counterexample to Conjecture 7.3.

**Exact root certificate.** Let \(u=k-4\), write \(H_k^*(x)=(1+x)^7G_k(x/(1+x)^2)\), and let \(\Delta(k)=\operatorname{disc}_t G_k(t)\). Exact real-root isolation gave:

| Faces of multiplicity \(k\) | \(\deg_k\Delta\) | Isolating intervals for all real zeros of \(\Delta\), in \(k\) | Smallest coefficient of \(\Delta(4+u)\) |
|---|---:|---|---:|
| Corner: \(x=0,y=0,z=0\) | 24 | \((-1/46,-1/47)\), \((-1/112,0)\), both simple | \(74484560323125/4\) |
| Opposite pair: \(x=0,x=1,y=0\) | 28 | None | \(265942008277/82944\) |

Thus both discriminants are strictly positive on \(k\ge4\). All four coefficients of each cubic are positive there, including its leading coefficient. Hence \(G_k\) has three distinct real roots, all negative. Each such root \(t\) gives two distinct negative reciprocal roots of \(tx^2+(2t-1)x+t=0\); the seventh root of \(H_k^*\) is \(-1\).

**Exact polynomials.** Each entry below is a vector in ascending powers of \(t\). Multiplying row \(j\) by \(\binom{k-4}{j}\) and summing gives the coefficient vector of \(G_k\).

| \(j\) | Corner | Opposite pair |
|---:|---|---|
| 0 | (241857, 34230456, 306365972, 296955388) | (241857, 34230456, 306365972, 296955388) |
| 1 | (398210, 54215409, 475368736, 453896024) | (399391, 54386445, 476916484, 455406827) |
| 2 | (445287, 58437471, 503209215, 474392901) | (452883, 59480966, 512423921, 483240241) |
| 3 | (332853, 42321963, 359047167, 335025702) | (349769, 44528939, 378064934, 352982342) |
| 4 | (159168, 19735302, 165465066, 153150054) | (179264, 22264684, 186888250, 173139790) |
| 5 | (44100, 5365620, 44578080, 40999860) | (57720, 7040420, 58596190, 53970940) |
| 6 | (5400, 648000, 5346000, 4892400) | (10390, 1252570, 10364260, 9507130) |
| 7 | (0, 0, 0, 0) | (770, 92400, 762300, 697620) |

Hall’s rank formula gave \(1,6,21,56,126,246,402,506,1\) flat count-vector types by rank. I counted flags with binomial subflat multiplicities and applied Theorem 4.9 at \(k=4,\ldots,13\). These ten values determine each coefficient exactly: on each varying face, the largest non-full subset in a flag has size at most three, so the three faces contribute total degree at most nine. A separate evaluation at \(k=14\) agreed.

The proposed geometric effect is visible: the three designated faces have union of rank **seven** at a corner versus **eight** with an opposite pair. Correspondingly, every gamma coefficient grows with degree **six** in \(k\) for the corner versus **seven** for the opposite pair. Yet after division by \(G_k(0)\), both cubics have the same limit, \(1+120t+990t^2+906t^3\). The rank difference changes the growth rate without causing a root collision.
