REPORT:
Neither five-clique Hoffman–Singleton construction yields a counterexample at \(k=7\). **Every edited graph contains an induced \(P_7\)**, including every graph without a dominating four-set. No graph reached the \(W_4\) test.

| Family | Parameter choices | With a dominating four-set | Without one | \(P_7\)-free |
|---|---:|---:|---:|---:|
| Color completions, \(f(0)=0\) | 4,940 | 3,340 | 1,600 | 0 |
| Independent matching switches | 1,048,576 | 1,047,590 | 986 | 0 |

**Color completions.** A single path formula certifies all 4,940 cases. Write \(P_i(t)=p(i,t-f(i))\), with arithmetic modulo 5. Then an induced \(P_7\), in order, is
\[
P_0(0),\ P_0(1),\ P_0(2),\ P_0(3),\ P_1(3),\ P_1(4),\ P_2(4).
\]
Within a \(p\)-row, adjacency means the colors differ by \(\pm1\); between distinct \(p\)-rows, adjacency means the colors agree. Thus the two row changes are new clique edges, and there are no chords. For the specified quadratic parameters, the exact unoriented \(P_7\) counts were **318,800** using two new edges and **625,500** using three, with no others.

**Independent switches.** Just seven half-rows sufficed: \(A_0,A_1,A_2,B_0,B_1,B_2,B_3\). For each witness, all 21 vertex pairs were checked in the edited graph. Fixing every switch bit appearing among those pairs preserves the witness, including its nonedges. The search covered all \(2^{20}\) matrices with 32 such certificates: 9 fixed four bits, 20 fixed five, 2 fixed seven, and 1 fixed nine. The separate domination test found a dominating four-set exactly when the complemented entries contained \(i\to e\to h\) on three distinct indices.

These two families are exhausted. The obstruction in both is an induced path, not a four-cop strategy; the general conjecture remains unresolved.
