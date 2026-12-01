REPORT:

**The signed-cubic hypothesis is false.** None of the 12,096 switching classes on connected simple cubic graphs with 10 or 12 vertices gives a counterexample. In every case, \(H^*\) has exactly \(r-1\) **distinct, strictly negative** roots. This exhausts the proposed family, not all matroids.

| Rank \(r\) | Switching classes | Distinct gamma polynomials | Square-free gamma degree | Sturm variations at \((-\infty,0,+\infty)\) | Common cuts for all gamma polynomials of that rank |
|---:|---:|---:|---:|---|---|
| 9 | 19 | 19 | 4 | \((4,0,0)\) | \(-6,-1,-1/4,-1/16,0\) |
| 10 | 1,197 | 367 | 4 | \((4,0,0)\) | \(-2,-1,-1/8,-1/32,0\) |
| 11 | 85 | 85 | 5 | \((5,0,0)\) | \(-8,-1,-1/2,-1/8,-1/64,0\) |
| 12 | 10,795 | 4,360 | 5 | \((5,0,0)\) | \(-2,-1,-1/4,-1/16,-1/128,0\) |

The cuts give a second exact certificate: signs alternate strictly in each row, ending positive at zero. For example, across **all** rank-12 signings, the minima of the sign-corrected integers \(b^5G(a/b)\) at the six cuts were respectively \(395271108,\ 71485485,\ 209651136,\ 5207297760,\ 12462173174304,\ 64\). Thus each intervening interval contains one negative root. Changing signs on edges changes the coefficients, but at fixed rank no gamma root crosses these separators. Under \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\), each negative gamma root gives two distinct negative reciprocal roots; even ranks have one additional simple root at \(-1\).

**Coverage and computation.** Closing under simple degree-preserving two-edge switches, retaining disconnected intermediates and identifying isomorphic graphs, gave 19 connected graphs on 10 vertices and 85 on 12. Normalizing a spanning tree to positive signs left 64 or 128 signings per graph; graph automorphisms reduced these to 4,992 representatives in total. For each representative, I computed flats from dependencies of the signed incidence matrix over \(\mathbb F_3\), obtained \(H^*\) by Propositions 4.6–4.7, and ran exact rational Sturm counts on the square-free gamma polynomial. As a reproducible check, the Petersen graph with one negative edge and all others positive has rank 10, 11,700 flats, and ascending gamma vector \((328,169900,4736771,20312106,12502714)\), also recovered independently from labeled flags.
