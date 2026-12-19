REPORT:

**No one-layer tripod selection on \(H\) is a counterexample.** One fixed, unscaled \((11:5)\)-coloring of \(H\) extends to every tripod choice on every tested face. The added vertices are private to their tripods, so these extensions work simultaneously without changing any old vertex’s colors.

The verified sphere embedding has 68 vertices, 78 edges, and twelve facial 13-cycles. I tested all \(12\binom{13}{3}=3432\) face–anchor choices, comprising 1716 symmetry orbits. Opposite-parity BFS gave odd girth exactly 13 both for \(H\) and for the superposition of all alternatives.

**Reproducible coloring certificate.** Label the seam vertices \(0,1,0,1\) modulo 11 in cyclic order. In each cap let \(s\) be the label at local seam column 2. Give columns \(1,2,3\) of rings 1 and 2 the labels \(s+(1,1,4)\) and \(s+(2,3,3)\), respectively. Increment by one along \(R_1[1]\) and \(R_2[2]\) in increasing column order, and along \(D_0[3]\) from ring 1 to seam column 0. Every edge changes label by \(\pm1\), so assigning a vertex labeled \(h\) the five colors \(h+\{0,2,4,6,8\}\pmod{11}\) gives adjacent vertices disjoint sets.

For an anchor set \(S\), I computed \(R_0(S)=\{S\}\) and \(R_{d+1}(S)=\{T:|T|=5,\ T\cap U=\varnothing\text{ for some }U\in R_d(S)\}\) over all 462 five-subsets. For gaps \(p,q,r\), the exact set of possible hub colors is \(R_q(S_A)\cap R_r(S_B)\cap R_p(S_C)\). Its size ranged from **1 to 16**: 132 choices forced a unique hub set, but none had an empty intersection.

Thus even the most restrictive choices do not conflict. This rules out the proposed one-layer mechanism at \(11/5\); it does not settle iterated insertions or the conjecture in general.
