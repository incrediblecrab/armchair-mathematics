REPORT:

**No counterexample can occur when \(t=20n+2\equiv3,5,6\pmod7\)**, equivalently \(n\equiv3,4,6\pmod7\). The exact rotation computation proves this exclusion for all \(n\) in these classes, not just for the tested family. It does not settle Sun’s conjecture in the remaining classes.

Since \(t\equiv2\pmod4\), Legendre’s three-square theorem supplies a starting triple \(a\). If a coordinate is divisible by 5, Proposition 7.1 gives a \(P\)-representation. Otherwise, signs normalize \(a\) to \((2,2,2)\pmod5\). Across all \(7^3\) residue triples, each of the three target norm classes had exactly 56 triples, each admitting exactly two rotations. Of those 56, respectively 30, 24, and 2 admitted zero, one, and two axial rotations; the last two were precisely the diagonal triples. Every mixed rotation of the normalized class produces a coordinate divisible by 5.

The shortest escape from a normalized triple is **exactly \(j+1\) rotations**, where \(j=\min_{i<l}v_7(a_i-a_l)\). It is finite because three equal coordinates cannot have norm \(2\bmod4\). At \(j=0\), a mixed rotation is immediately available. At \(j>0\), only the two axial rotations are integral, and both preserve the normalized class. Writing \(a=A(1,1,1)+7^jv\), the exact residue check found that for all 336 off-diagonal \(v\bmod7\), at least one axial numerator sends \(v\) off the diagonal. That rotation lowers \(j\) by one; neither can lower it faster.

For \(a_k=(5\cdot7^k-3,-3,-3)\), breadth-first search independently returned distance \(k+1\) for every \(1\le k\le64\). Since \(j=k\) and \(t_k\sim25\cdot49^k\), the family attains the logarithmic delay rate allowed by \(5\cdot7^j\le\sqrt{2t}\). At \(k=4\), despite the five-step delay, the exact ordered signed count was \(r_f(144048022)=16512\). One certificate is
\[
144048022=2271^2+66^2+25\cdot2357^2,\qquad P(227,1185,-1172)=7202401.
\]
