REPORT:

No counterexample: **all \(2^{52}\) cross-core pairs of root placements have different stable principal specializations**, even with no limit on the number of exceptions. For every tree \(A\) from the \((1,1)\)-link core and \(B\) from the \((1,2)\)-link core, the exact certificate is
\[
[h^3]\,h^{286}\bigl(S_A(1-h)-S_B(1-h)\bigr)=-\tfrac12,
\qquad S_T=\operatorname{ps}(X_T).
\]

The rooted recurrence first separated all \(352^2=123{,}904\) pairs with at most two exceptions per side, including unequal exception counts: at \(q=3\) modulo \(998244353\), there were zero ties and the product of squared differences was \(944329932\). The cubic coefficient explains why adding exceptions cannot produce a tie:

| Link lengths | Three-edge stars | Three-edge paths | \([h^3]h^{286}S_T(1-h)\) |
|---|---:|---:|---:|
| \((1,1)\) | 310 | 834 | \(-1889581/4\) |
| \((1,2)\) | 316 | 822 | \(-1889579/4\) |

These counts are placement-independent. Both cell roots have degree two and neighbor degrees \(\{2,3\}\), so switching roots preserves both the star count \(\sum_x\binom{d_x}{3}\) and the path count \(\sum_{xy\in E}(d_x-1)(d_y-1)\): the change to the internal path sum from attaching a cell at core vertex \(i\) is always \(3d_i^{\rm core}\), and core-edge contributions depend only on core degrees. Matching counts also agree across all placements: fixing a \(k\)-edge core matching leaves \(2k\) cells with their root deleted and \(26-2k\) unrestricted cells. The two root deletions have identical matching polynomials, as do the two cores.

In edge inclusion–exclusion, a selected component of size \(j\) contributes \(h^j/(1-(1-h)^j)\) after normalization, apart from the edge sign. Thus only sets of at most three edges affect the cubic coefficient. Contributions from at most two edges and from three-edge matchings agree. The first core has **six more connected triples** and hence six fewer triples consisting of a two-edge path and a disjoint edge. Their respective cubic contributions are \(-1/4\) and \(-1/6\), giving \(6(-1/4+1/6)=-1/2\). This rules out the proposed construction, not a counterexample elsewhere.
