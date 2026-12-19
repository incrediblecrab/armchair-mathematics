REPORT:

**The dihedral \(s=15\) family is ruled out, even before signing.** No \((121,16,2)\) biplane has the proposed factor set invariant under both \(x\mapsto x+1\) and \(x\mapsto -x\) on \(\mathbb Z_{16}\). This gives no counterexample to Payne’s conjecture and does not settle unrestricted \(s=15\).

The obstruction is the unique required rotation orbit of length 8. Its seed \(F\) is fixed by the half-turn. Counting diameter incidences and diameter pairs forces \(F\) to contain exactly two diameters. Their indices must be opposite modulo 8: otherwise some translate overlaps \(F\) in exactly one diameter, while common non-diameter edges occur in half-turn pairs, contradicting the required intersection size 2. Normalize the diameters to \(\{0,8\}\) and \(\{4,12\}\). Since the length-8 orbit is unique, some reflection \(x\mapsto t-x\) fixes \(F\); preserving those diameters leaves only \(t=0,4\) modulo 8.

For an exact enumeration, encode the remaining edges by seven sets \(M_d\subseteq\mathbb Z_8\), \(1\le d\le7\): each \(i\in M_d\) contributes \(\{i,i+d\}\) and its half-turn translate. Require \(\sum_d|M_d|=7\), \(M_d=t-d-M_d\), and \(|F\cap(F+j)|=2\) for \(1\le j\le7\). The results were:

| Reflection parameter \(t\) | Seeds meeting all translate intersections | Minimum \(\sum_{v=0}^7\max(0,\deg_F(v)-2)\) | Spanning 2-factors |
|---|---:|---:|---:|
| 0 | 1,152 | 2 | 0 |
| 4 | 1,152 | 2 | 0 |

Every surviving seed had sorted step counts \((2,2,2,1,0,0,0)\), but **none had degree 2 at every vertex**. An independent enumeration imposing degrees first also returned zero length-8 orbits. Thus no support reaches the rectangle XOR test or the \(242\times242\) lift.
