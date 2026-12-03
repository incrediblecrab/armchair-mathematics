REPORT:

**No counterexample exists in the tested family.** For \(k=4\), odd \(m=n-s\), and \(0\le d\le3\), the exact search covered five nonempty cycle bags, each independently chosen to be a clique or an independent set, and at most four core attachment-mask classes. Of 219 strict-budget patterns surviving the necessary chord test, 218 were target-free. Only two passed every missing-spoke insertion, only one passed every missing-chord insertion, and none passed both.

| \(d\) | Surviving patterns | Target-free | Saturated |
|---:|---:|---:|---:|
| 0 | 44 | 44 | 0 |
| 1 | 101 | 101 | 0 |
| 2 | 68 | 67 | 0 |
| 3 | 6 | 6 | 0 |

**Closest miss:** Take a \(C_5\) labeled \(0,1,2,3,4\) cyclically, add a vertex \(x\) adjacent to \(0,1,2\), then add three universal vertices. This gives \(s=4,n=9\) and **29 edges**, one below the conjectured \(6+4\cdot5+\operatorname{sat}(5,P_4)=30\). Both missing spokes work, but only two of the five missing chords work. For example, adding \(02\) fails: after stripping the three universal vertices, only \(0\) and \(2\) have degree four. In the neighborhood of \(0\), vertex \(4\) is isolated; in the neighborhood of \(2\), vertex \(3\) is isolated. Neither neighborhood contains a \(P_4\).

The search had no arbitrary order cutoff. Write \(r_i\) for bag sizes, \(b_i\) for their clique numbers, and \(R=\sum_i r_i\). Every inserted chord must belong to a \(K_{s+2}\), so bag \(i\) can omit at most \(d+\min(b_{i-1},b_{i+1})\) core neighbors per vertex. With \(H\) rim edges, this gives
\[
H-\sum_i r_i\min(b_{i-1},b_{i+1})\ge R-5:
\]
indeed, replacing each minimum by the average leaves a lower bound of \(\sum_i [e(B_i)+(r_{i-1}+r_{i+1})(r_i-b_i)/2]\), whose \(i\)-th term is at least \(r_i-1\). The strict budget therefore forces \(R<13+d-d(d-1)\). Extra universal core vertices need not be enumerated: adding one and increasing \(s\) by one preserves both the edge deficit and the insertion verdicts, since a universal vertex can replace or swap with a center vertex in any witness.

Two exact computations agreed: one used capacitated path words and maximum common-neighborhood clique size; the other expanded the graphs and tested every individual missing edge. **This rules out the five-bag hypothesis, not the conjecture.**
