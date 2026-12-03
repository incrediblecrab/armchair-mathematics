REPORT:

**No counterexample survived.** Across 86,726 labeled seed/singleton cases, every case had a base satisfying both conditions. In fact, **all 980,864 one-sided polynomial matches passed the full seed join test**. Counts use one side of the distinguished hyperplane \(h\) and include symmetry-orbit multiplicities.

| Seed catalogue | Seed/singleton cases | Bases with \(U_B=Q\) | Also lattices |
|---|---:|---:|---:|
| \(H_3\) subsets of sizes 9–12 | 3,390 | 14,100 | 14,100 |
| \(F_4\) subsets of size 12 | 72,576 | 920,448 | 920,448 |
| Four-direction grid: 74 nice labeled tuples, all admissible singletons | 254 | 1,696 | 1,696 |
| Coned affine \(G_2\), levels \(-1,0,1\), all subsets of size at least 9 | 10,482 | 44,028 | 44,028 |
| Non-Fano seed and both arrangements of Example 5.3 | 15 | 248 | 248 |
| \(\mathcal F_{1,2},\mathcal F_{2,1},\mathcal F_{2,2}\) | 9 | 344 | 344 |

**Self-gluing these seeds is ruled out for every multiplicity \(k\ge2\).** At a common base, the degree-\((n-1)\) coefficient of \(U_B=Q\) is one, so \(E\setminus\{h\}\) is a separation mask. It bounds every \(h\)-absent mask. Consequently a seed join contains \(h\) exactly when at least one operand contains \(h\). Coordinatewise joins therefore preserve agreement on the shared bit. Every synchronized tuple is realizable by rescaling its chamber representatives to the same nonzero \(h\)-value, so these coordinatewise joins are joins in the glue. The glued poset has a bottom and hence is a lattice. At that **same repeated base**, the one-sided polynomial is \(Q^k\); antipodal completion and palindromicity give \((1+t)Q^k\).

As a direct check, take two copies of the non-Fano seed with defining forms \(x,x-y,x+y,x-z,x+z,y-z,y+z\), sharing \(x\). In each copy the two nonsingleton blocks are \(\{x-y,x+y,y-z\}\) and \(\{x-z,x+z,y+z\}\). The glued partition passed the transversal and singleton-flat checks. At \((x,y_1,z_1,y_2,z_2)=(1,3,2,3,2)\), its 512 regions had histogram
\[
(1,5,14,30,51,71,84,84,71,51,30,14,5,1).
\]
Of 2,176 distinct pair unions, 1,664 were not themselves masks; **all 2,176 had a join**.

The proposed obstruction is dead on these catalogues. The earlier log’s unspecified 1,887 pairs cannot be identified with the \(H_3\) run: their counts differ. The general question remains open.
