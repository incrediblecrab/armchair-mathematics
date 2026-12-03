REPORT:

**No counterexample.** At \(n=35\), all 126 prescribed splits strictly lose to \(C(7,21)\), the unique winner among the 17 balanced-comet parameters. The best split has \(b=1\) and \(s=9\) or \(10\): seven leaves at each endpoint of \(v_0,\ldots,v_{19}\), plus one leaf at either middle vertex. Its gap is between \(3.001188\) and \(3.001189\) times the winning comet gap.

The extended search ruled out **all 1,205,221,800 positive-load parameter choices up to reflection** for \(21\le n\le199\), allowing arbitrary positive leaf counts at both endpoints and one interior site. At every order, the best split had equal endpoint loads and one extra leaf at a middle path vertex. For fixed \((k,m)=(7,8)\), the winners were exactly \(b=1\) and \(s\in\{\lfloor L/2\rfloor,\lceil L/2\rceil\}\), where \(L=n-16\).

**Exact gap certificates.** Each integer \(a\) in a gap column certifies \(a\le 2^{72}g\le a+1\). Here \(G_n\) is the smallest same-order balanced-comet gap.

| Case | Split tree | \(2^{72}g(T)\) lower endpoint | \(2^{72}G_n\) lower endpoint | Certified \(g(T)/G_n\) interval |
|---|---|---:|---:|---:|
| Closest overall, \(n=22\) | \(C(5,11)\) plus one leaf at its middle path vertex; comparator \(C(5,12)\) | 8808939197737514616 | 3242624229651355742 | \([2.716608084,\,2.716608085]\) |
| Prescribed sweep, \(n=35\) | \(C(7,20)\) plus one leaf at either middle path vertex; comparator \(C(7,21)\) | 465157817624060 | 154991223534857 | \([3.001188,\,3.001189]\) |

The certificates use the full adjacency matrix, not an assumed spectral center. At rational \(x>0\), eliminating the leaves gives leading minors with signs determined by \(D_{-1}=0,\ D_0=1,\ D_{i+1}=(x^2-a_i)D_i-x^2D_{i-1}\). Their sign variations count eigenvalues above \(x\), so rational bisection isolates the two largest roots. The extended sweep also used certified gap lower bounds to discard losers without isolating both roots individually. Allowing an empty endpoint adds only previously covered trees, strict losses, or actual balanced comets. This rules out the proposed split family, not other tree shapes.
