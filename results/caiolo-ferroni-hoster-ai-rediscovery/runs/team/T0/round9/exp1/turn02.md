REPORT:

**H1 is excluded for both attachment points.** Every single block raises \(G(s)\) at the parent’s quadratic minimum, but even the optimal *fractional* packing recovers less than 57% of the deficit. Thus no admissible labeled packing on either parent is a counterexample to Conjecture 7.3.

| Attachment \(u\) | Rank-4 flats / candidate blocks | Parent \((A,B,C)\) | \(s=-B/(2C)\) | Exact fractional maximum of \(G(s)\) |
|---|---:|---|---:|---:|
| \(e_3\) | 3302 / 282 | \((42768,226835,64456)\) | \(-32405/18416\) | \(-23052533689195/339149056\) |
| \(e_1+e_2\) | 3252 / 278 | \((42768,226357,63928)\) | \(-226357/127856\) | \(-278496672038193/4086789184\) |

I enumerated the flats by intersecting the 364 ambient hyperplane traces and ranking the results over \(\mathbb F_3\). Flag counts gave the following single-block corrections. An independent check using Propositions 4.6–4.7 agreed at \(x=0,1,-1\), which determine the palindromic quartic, for both parents and all 560 corrections.

| Block orbit | \(e_3\): multiplicity; \((\Delta A,\Delta B,\Delta C)\) | \(e_1+e_2\): multiplicity; \((\Delta A,\Delta B,\Delta C)\) |
|---:|---|---|
| 0 | 1; \((-16848,-51238,-11438)\) | 1; \((-16848,-51238,-11438)\) |
| 1 | 243; \((-208,-1650,-598)\) | 162; \((-208,-1650,-598)\) |
| 2 | 2; \((-1296,-7570,-2006)\) | 72; \((-216,-1699,-608)\) |
| 3 | 36; \((-648,-4739,-1580)\) | 3; \((-432,-2732,-764)\) |
| 4 | — | 27; \((-624,-4570,-1508)\) |
| 5 | — | 1; \((-1296,-7548,-1982)\) |
| 6 | — | 12; \((-648,-4701,-1538)\) |

**Exact LP certificate.** For both parents the optimum is \(z_H=1/4\) for every block: a rank-four flat lies in at most four ambient hyperplanes. For a compact dual certificate, let each digit of a row count the blocks of the corresponding orbit containing a rank-four flat. Use the following realized rows as the matrix \(P\), in the orbit order above:

- \(e_3\): `0004, 0301, 0310, 1300`.
- \(e_1+e_2\): `0000301, 0030001, 0030010, 0201100, 0210100, 1030000, 1300000`.

With \(c_j=|\mathcal O_j|\Delta_j(s)\), the exact dual weights are \(w=(P^\mathsf T)^{-1}c\); all entries were checked positive. Each row gives \(P\bar z\le\mathbf1\) for the orbit averages of **any** feasible labeled packing. Since every listed row sums to four, the weighted bound is attained by \(z_H=1/4\). No symmetry assumption on an integral packing or branching step is needed.

The ordinary attachment changes four block orbits into seven, but neither placement loses its negative separator. For each resulting matroid, \(G(0)>0\) and the gamma coefficients are nonnegative. Hence \(G(s)<0\) forces two negative gamma roots if \(G\) is quadratic, or one if it is linear. Under \(t=x/(1+x)^2\) these give negative real Chow zeros, with the remaining zeros at \(-1\) in the linear case. This settles H1, not the general conjecture.
