REPORT:
**No counterexample.** Every tested patch admitted an exact \(3/8\)-marginal law with empty-port probability at least \(3/8\). The largest certified minimum of \(\Pr(\text{at least two ports selected})\) was **\(3/8\)**, below the proposed \(1/2\) threshold.

| Census | Cases | Optimum \(1/4\) | Optimum \(5/16\) | Optimum \(3/8\) |
|---|---:|---:|---:|---:|
| Connected patches through 13 vertices, counted by marked vertex deletions from capped graph classes | 483,228 | 478,917 | 3 | 4,308 |
| Hamilton-cycle presentations with a matching saturating the nonports, odd orders 9–23, modulo dihedral symmetry | 170,815 | 170,808 | 0 | 7 |

The optima are exact. If \(K\) counts selected ports, \(e=\Pr(K=0)\), and \(t=\Pr(K=3)\), then \(\mathbb E K=9/8\) gives \(\Pr(K\ge2)=1/8+e-t\). Also \(2\Pr(K\ge2)\ge1/8+e\ge1/2\), so an eight-row law attaining \(1/4\) certifies optimality. The remaining optima had matching rational primal and dual certificates.

**A rebuildable patch attaining \(3/8\).** Take the cycle \(0,1,2,3,4,0\), attach leaves \(u,v\) to \(0,1\) respectively, and mark \(u,v,3\). Selecting all three ports leaves only vertex \(3\) selected on the cycle. The cycle contributes at most two vertices and has expected contribution \(15/8\), so \(t\le1/8\). The identity above forces \(\Pr(K\ge2)\ge3/8\). Equality is attained by choosing uniformly from these eight independent sets, counting the repetition:
\[
\{2,4,u,v\},\quad \{0,2\},\quad \{0,2,v\},\quad
\{1,4\},\quad \{1,4\},\quad \{3,u,v\},\quad \{0,3\},\quad \{1,3,u\}.
\]

**The reflected-double strategy cannot produce a vertex-minimal counterexample.** Suppose all smaller eligible graphs admit the required marginals. Capping the patch by one vertex supplies a law with \(e\ge3/8\). If two ports have no common neighbor, adding their edge instead is planar and triangle-free and supplies a law with \(e\le1/4\). Mixing gives \(e=3/8\), hence \(\Pr(K\ge2)=1/2-t\le1/2\). If every pair shares a neighbor, the degree bound leaves two cases: one common center, or three distinct pair-neighbors forming an alternating six-cycle with the ports. Exact boundary LPs gave upper bounds \(1/2\) and \(3/8\), respectively, over all 9 and 13 vertices of the corresponding boundary-law polytopes. Mixing their certificates covers the interiors. Thus the two reflected copies couple in every case under the smaller-graph assumption.

This rules out a *smallest* violation from this construction, not a violation elsewhere. No eligible graph and integer weights with \(8A<3W\) were found; the fractional conjecture remains unresolved by these tests.
