REPORT:

**No counterexample.** The Vámos parity trade preserved every line sum and changed \((V,Q)\) by exactly \((-24b,-4(b-1))\), as predicted. But for both inequivalent choices of three legs, the minimum big-nef \(Q\) was **3** at \((a,b)=(6,2)\) and **6** at \((7,2)\), allowing arbitrary other integral heights under the specified cap.

Two even planes through an active point force \(2(b+1)\le a\), leaving 16 of the 28 parameter pairs. Across all 16, the exhaustive search with heights invariant under the trade stabilizer found no \(V>0,\ Q\le0\). Without symmetry restrictions, the search excluded \(Q<0\) whenever \(a-2(b+1)\in\{0,1\}\), and also at \((8,2)\). The first unresolved pair is \((9,2)\): 39 of 41 maximum-plane branches were excluded. Both open branches have maximum height four, at representative mask \(51\) for legs \((0,1,2)\) or \(21\) for legs \((0,2,3)\). The evidence disfavors this trade as a route to a counterexample; the asymmetric search is not complete.

**A certified traded class attaining \(Q=3\).** Use singleton masks \(1,2,4,\ldots,128\), with legs \(3,12,48,192\) in order. The four-point planes are \(15,51,60,195,204\); the other planes are all triples not contained in those five. Trade on legs \((0,1,2)\) with \(a=6,b=2\). The final nonzero proper-flat heights are:

| Flat | Height | Masks |
|---|---:|---|
| Line | 1 | 20, 24, 36, 40 |
| Plane | 1 | 22, 25, 37, 42, 84, 88, 100, 104, 137, 168 |
| Plane | 2 | 60, 161 |
| Plane | 3 | 21, 26, 38, 41, 148, 152, 164 |

The midpoint has \((V_0,Q_0)=(59,7)\); the traded class has **\((V,Q)=(11,3)\)**. Independently, the LLPP inverse-bundle expansion gives degree contributions \(1,-6,15,-13\), summing to \(\chi_M([L_D^{-1}])=-3\), and its top intersection gives \(11\).

All **477 strict intervals** admit integral witnesses. Explicitly, writing \(u_i\) for unit mass at singleton mask \(i\), the witnesses on \([P,E]\) for \(P\) empty or a point are:

| \(P\) | Mass vector |
|---|---|
| \(0,1,2,64,128\) | \(u_4+u_8+2u_{16}+2u_{32}\) |
| \(4\) | \(3u_{16}+3u_{32}\) |
| \(8\) | \(u_1+3u_{16}+2u_{32}\) |
| \(16\) | \(3u_4+3u_8\) |
| \(32\) | \(2u_1+3u_4+u_8\) |

For every remaining \([P,B]\), start with zero masses. On \([0,H]\) for a plane \(H\), put one unit at each of \(4,8\) incident with a positive line contained in \(H\). On \([p,H]\), put \(z(p\cup q)\) at each point \(q\in H\setminus p\). On \([L,E]\) for a line \(L\), put \(z(H)-z(L)\) at the least point of \(H\setminus L\) for each plane \(H\supset L\). In every case put the unused part of \(z(B)-z(P)\) at the least point of \(B\setminus P\). These masses meet every intermediate demand and concatenate along flags.
