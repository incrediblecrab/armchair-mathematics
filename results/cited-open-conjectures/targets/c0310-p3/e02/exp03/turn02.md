REPORT:

**All 576 tested residue sums were strictly positive.** None of the nine parity-split minors, at either \(u=1\) or \(u=4\), produced a negative residue class modulo 32. The proposed test found no counterexample.

For each minor \(D(a,b)=\det[c_{i+j}(a,b)]\), I computed the 32 coefficients of \(D(u,t)\bmod (t^{32}-1)\) from the product in (8.4), using 32nd-root evaluations and signed CRT with prime product exceeding \(2(2m)![u(N+1)]^S\). The smallest residue sum occurred at \((m,g,u,\ell)=(4,0,1,28)\). For \(I=(0,\ldots,7)\) and \(J=(0,2,4,6,9,11,13,15)\), its exact value was
\[
[t^{28}](D(1,t)\bmod(t^{32}-1))
=7732757846964403167748205378073500698860027975716338244538707949164794058481852803318808576.
\]

For each fixed \(u\), the smallest residue sum **relative to the mean** increased with both \(m\) and \(g\). Direct integer determinants confirmed the parity check: \(D(1,-1)<0\) for \(m=6\) at every tested gap, although every residue sum was positive. The negative evaluation means the odd classes had greater *combined* weight, not that any class was negative.

The residue-sign hypothesis is ruled out on this grid. The evidence is consistent with the conjecture, but positive sums can mask negative individual coefficients even within these nine minors.
