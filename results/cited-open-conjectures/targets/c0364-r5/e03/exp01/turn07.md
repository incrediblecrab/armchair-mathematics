REPORT:

**No counterexample was found.** Across 270 completed rank-seven and 518 completed rank-eight vertex cones, I counted unit LR tableaux for every boundary Hilbert generator with a fractional lift. There were 998 distinct such boundaries in rank seven and 8,381 in rank eight. The minimum coefficient was **4** in both ranks: one boundary attained it in rank seven and six did in rank eight.

For the original rank-seven seed and its rank-eight extension, the exclusion is stronger than a bounded search. I considered every vertex basis drawn from rhombi tight at the respective seed, allowing the new integral boundary to be arbitrarily large. The nonzero maximal minors had absolute values \(2,4,6,8\). For residue orders \(2,3,4,6,8\), respectively, there were \(13,6,20,6,4\) candidate fractional residues in rank seven and \(31,10,30,10,4\) in rank eight. Every case was excluded by exact rank or infeasibility certificates, or by exhibiting four distinct integer hives with the same boundary. Thus **neither seed’s tight rhombi can supply a basis for a fractional coefficient-three vertex**.

The closest rank-seven example illustrates why fractionality alone is misleading:
\[
(\lambda,\mu,\nu)=((5,5,4,2,2,2,0),(3,3,3,1),(8,6,5,4,3,2,2)).
\]
Its full fiber has dimension three and a half-integral vertex, but \(F(1)=4\) and \(F(2)=10\). An exact tableau certificate works at every scale: let \(a\) count threes in row 3, and let \(z,w\) count fours in rows 4 and 5, respectively. All other multiplicities are forced: row 1 uses all the ones, row 5 cannot contain a two by column strictness, and row 7 cannot contain a two because the total numbers of twos and threes agree. The remaining LR inequalities are exactly
\[
0\le z\le\lfloor M/2\rfloor,\qquad z\le a\le M-z,\qquad 0\le w\le M-2z.
\]
Hence \(F(M)=\sum_z(M-2z+1)^2=\binom{M+3}{3}\). At unit scale the fractional vertex is \((a,z,w)=(1/2,1/2,0)\), while the four tableaux have \(z=0\) and \(a,w\in\{0,1\}\).

The evidence favors the conjecture. The proposed route is exhausted for the two specified sets of seed rhombi, not for arbitrary vertex bases or partitions.
