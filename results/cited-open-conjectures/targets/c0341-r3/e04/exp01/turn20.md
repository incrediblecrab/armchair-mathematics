REPORT:

**No counterexample was found.** For unit weights, the decisive integer is \(kW-(2k+1)A=kd-A\), where \(A=\alpha(G)\) and \(d=W-2A\). A violation requires at least \(+1\). An explicit family attains \(-1\) for every \(k\) and approaches the conjectured bound arbitrarily closely from below.

**Small-core search.** I ruled out a unit-weight violation for every positive path-length assignment on every simple biconnected planar core of minimum degree at least three with at most nine vertices, for **all \(k\ge2\)**. The computation enumerated 1,252,200,768 length-parity assignments on 4,240 cores; the omitted sparser cores failed the initial edge-count bound. Independence numbers were computed exactly. For survivors, retaining paths with bipartization number \(t\ge d\) and total base length \(m_R\) certified
\[
2(A-kd)\ \ge\ |V(H)|-m_R+(2k+3)t-(2k+1)d.
\]
The right side is nondecreasing in \(k\), so these exclusions have no cutoff on \(k\) or subdivision lengths. All \(2^{30}\) parity assignments on the icosahedron and all 1,577,058,304 assignments on seven selected 13-vertex and five selected 14-vertex critical cores were also ruled out.

**Rebuildable near miss.** Start with \(C_{2k+3}\). Choose a degree-two vertex \(y\) with neighbors \(u,v\), add a second common neighbor \(z\) of \(u,v\), and join \(y\) to \(z\) by a private path of length \(2k+1\). After \(d-1\) such operations, the graph is planar and has odd girth exactly \(2k+3\): an odd cycle avoiding the new path projects to an old odd closed walk, while the path and the two edges through \(u\) attain the bound. Each operation adds \(2k+1\) vertices and increases \(\alpha\) by exactly \(k\), whether or not an old neighbor is selected. Thus
\[
W=(2k+1)d+2,\qquad A=kd+1,\qquad \tau=d,\qquad kW-(2k+1)A=-1.
\]
Recursive \((W:A)\)-colorings matched the incidence lower bound. For example, at \(k=3,d=17\), **\(\chi_f=121/52=7/3-1/156\)**. For fixed \(k\), the gap is \(1/[k(kd+1)]\), so no uniform positive improvement to the odd-girth bound is possible.

The hypothesis looks **exhausted on the tested cores**: even the ideal pruning case \(\tau=d\) produces sharp near misses rather than violations. The larger-core search was not exhaustive, and excluding unit-weight certificates does not exclude other vertex weights.
