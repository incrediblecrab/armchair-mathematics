REPORT:

No counterexample was found. The search exhausted **every branching kernel with 12 through 17 edges**, including all reduced chain parities. By chain reduction, this excludes strict violations for arbitrary chain lengths on those kernels. Combined with the reported search through 11 edges, any counterexample other than an even path must have **at least 18 kernel edges**.

| Kernel edges | Direct-edge orbits passing both filters | Parity orbits checked by exact eccentricities |
|---:|---:|---:|
| 12 | 6,024 | 22,901 |
| 13 | 20,648 | 78,587 |
| 14 | 74,697 | 283,786 |
| 15 | 285,329 | 1,081,612 |
| 16 | 1,140,183 | 4,313,485 |
| 17 | 4,759,568 | 17,969,599 |
| **Total** | **6,286,449** | **23,749,970** |

**Closest survivor.** Take \(K_4\) on \(\{0,1,6,7\}\) without edge \(01\), and \(K_4\) on \(\{2,3,4,5\}\) without edge \(23\). Add leaf edges \(1\!-\!8\) and \(3\!-\!9\), and join the two blocks by the path \(0\!-\!10\!-\!11\!-\!2\). This graph has 13 kernel edges and \((p,c,h)=(2,4,4)\). Its eccentricities in vertex order \(0,\ldots,11\) are
\[
(6,8,6,8,7,7,7,7,9,9,5,5),
\]
so its radius is exactly \(5\). The degree pairs \((1,3),(2,2),(2,3),(3,3)\) occur \(2,1,2,10\) times, respectively. Hence
\[
R-\mathrm{rad}
=\frac{2}{\sqrt3}+\frac12+\frac{2}{\sqrt6}+\frac{10}{3}-5
=\frac{4\sqrt3+2\sqrt6-7}{6}>0.
\]
This is the minimum over **survivors**, not over graphs discarded by the filters.

**The \(h\) filter is stronger than hypothesized.** For \(h=0,1,2,3,4\), the respective upper bounds on kernel edges compatible with the filter are \(5,8,11,15,19\). To obtain them, write \(b\) for the branch count. There are \(b-1+c\ge b-1+h\) branch-to-branch chains, so the kernel edge count is at most \(\sum_{\rm branch}d_v-(b-1+h)\). At fixed \(b\) and degree sum, concavity minimizes \(\sum_{\rm branch}\sqrt{2d_v}\) by concentrating all degree above three at one vertex. Testing those extremal degree vectors with integer square-root bounds gives the stated limits.

Thus the filter is promising for pruning, but the survivors give no evidence against \(R\ge\mathrm{rad}\). Any remaining counterexample needs **\(h\ge4\)**, rising to **\(h\ge5\)** at 20 kernel edges. The general statement remains unresolved.
