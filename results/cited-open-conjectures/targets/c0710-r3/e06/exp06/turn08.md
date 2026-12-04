REPORT:

No counterexample. At \(N=57\), the benchmark has 12 squares. The exact join over primitive progressions with \(q\le3600\) found only two pairs of six-hit blocks with room for a seventh hit between them. Neither had that hit. This bounded search is not a complete rational-point list.

The shared-parameter test did give **834 certified exclusions** among 1,800 audited sets that passed the earlier four-index cuts and the reported six-index cut. **None was verified to survive all earlier five-index cuts**, so the number certified *new* relative to the full research log is zero. The search was not exhaustive: it stopped at 25,000 sets, of which 23,367 had disjoint nonempty finite projections at some common good prime. Disjointness alone does not exclude the infinity residue.

**One reproducible exclusion.** Take \(A=(0,2,5,7,15,22)\), middle hit \(h=26\), \(d=33\), and \(B=(0,2,7,11,18,23)\). This proposes 13 hits at \(A\cup\{26\}\cup(33+B)\) in \([0,56]\). At \(p=29\), retain every finite residue \(t\) for which the nonzero \(t+i\) in a block all have the same quadratic character. Direct enumeration gives
\[
D_A=\{23\},\qquad D_B=\{8\},\qquad D_B-33=\{4\}.
\]
Thus both blocks pass separately at 29, but no finite residue satisfies \(t_B=t_A+33\).

For the remaining residue, put \(L=2\cdot7\cdot11\cdot18\cdot23=63756\). The curve \(y^2=\prod_{i\in B}(t_B+i)\), under \(X=L/t_B,\ Y=L^2y/t_B^3\), becomes
\[
Y^2=\prod_{i\in B\setminus\{0\}}(X+L/i).
\]
Write \(P_\pm=(0,\pm L^2)\) and \(D=[P_+-\infty]\). The split 2-descent has 28 binary coordinates: four squareclasses on \(\{-1,2,3,5,7,11,23\}\). The local pairing equations from the branch divisors and \(D\), supplemented by \(X=12\) at 2 and \(X=-31876\) at 11, have rank 23. Subtracting the four rational 2-torsion dimensions gives Jacobian rank at most one.

Modulo 29, \(D\) has order 26. Modulo \(29^2\), the monic Mumford polynomial of \(28D\) is \(X^2+783X+464\), giving \(\log(26D)/29=(24,26)\bmod29\) in the basis dual to \((1,X)dX/(2Y)\). The annihilating differential therefore reduces, up to scale, to \((26-24X)dX/(2Y)\). It is nonzero at both \(P_\pm\), so each disk contains only its known rational point. A finite \(t_B\) reducing to infinity would give \(X\ne0\) in one of those disks. This closes the obstruction without assuming a complete rational list.

The join is promising as an exclusion method, not as evidence of a winning progression. The results are consistent with \(Q(57)=12\); they do not prove it.
