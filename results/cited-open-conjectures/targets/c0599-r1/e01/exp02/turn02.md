REPORT:

The converse-only hypothesis is false at \((d,n,p)=(6,13,1)\). The exact minimum on 20 vertices is **57 induced 3-paths**, and every minimizer is a \(K_7\) plus a 13-vertex minimizer. No graph without a \(K_7\) component ties or beats the padded optimum.

The padded benchmark is \((\tau,\nu)=(81,57)\): the explicit 13-vertex graph tested above has \((46,57)\), and \(K_7\) adds 35 triangles and no induced paths. The paper’s six-triangle minimum for the 13-vertex complement certifies base optimality, since \(\nu(F)=39+3\tau(\overline F)\).

For the exclusion, suppose a 20-vertex maximizer of \(\tau\) has no \(K_7\) component. Since \(\nu=300-3\tau\), it has \(\nu\le57\). Lemma 16 says every vertex centers at least two induced paths; since \(57/20<3\), some vertex centers **exactly two**. Its closed neighborhood is therefore \(K_7\) minus two edges. Enumerating all 12 inequivalent identifications of the four exterior endpoints gave these **upper bounds** on total triangles:

| Missing root edges | \(1+1+1+1\) | \(2+1+1\) | \(2+2\) | \(3+1\) | \(4\) |
|---|---:|---:|---:|---:|---:|
| Adjacent | 80 | 76 | 76 | 72 | impossible |
| Disjoint | 78 | 74 | 76 | 71 | 70 |

The columns give exterior endpoint multiplicities. For exterior graph \(J\), boundary degrees \(b_i\), and \(C=\overline J\), the exact identity \(\tau(J)+\tau(C)=52+\tfrac12\sum_i b_i^2\) bounds the exterior contribution. Specifically, \(C\) has 41 edges; for a maximum-degree vertex \(v\) of degree \(D\), its neighborhood spans at least the sum of the \(D\) smallest other degrees minus 41 edges, each giving a triangle through \(v\). Completing all marked exterior vertices to a clique upper-bounds the crossing triangles. Even the largest resulting bound, **80**, excludes both a strict improvement (\(\tau\ge82\)) and a tie (\(\tau=81\)).
