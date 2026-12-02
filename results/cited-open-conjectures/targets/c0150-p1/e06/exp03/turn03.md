REPORT:

**No counterexample.** Among all 5,399 nonisomorphic cores of orders 9–14, exactly two pairs agree on three independent color variables: one pair at order 13 and one at order 14. For both pairs, an exact coefficient proves that attaching the same rooted tree at every vertex **cannot** make their stable principal specializations equal, regardless of gadget size.

For core orders 9 through 14, the numbers of distinct labeled three-color histograms were respectively \(47,106,235,551,1300,3158\), out of \(47,106,235,551,1301,3159\) trees. Both nonsingleton buckets had size two. Testing all 15 rooted gadgets of orders 3–5 gave **zero ties in 30 lift comparisons**. At \(q=3\bmod 998244353\), the product of the 30 squared residue differences was \(682470737\).

**Exact obstruction.** Let \(u=1-q\), let \(R\) be any rooted tree of order \(r\), and write \(F_{A,R}\) for the stable specialization of the lift of core \(A\). The table gives the first nonzero term of \(u^{nr}(F_{A,R}-F_{B,R})\). In each parent list, entry \(j\) is the parent of vertex \(j\), starting at \(j=1\) with root \(0\).

| Core order \(n\) | Parents of \(A\) | Parents of \(B\) | First nonzero term |
|---|---|---|---|
| 13 | `0,0,1,2,2,3,4,4,6,7,9,9` | `0,0,0,1,2,4,4,5,5,6,7,8` | \(u^3/24\) |
| 14 | `0,0,0,0,1,1,2,2,2,5,7,10,10` | `0,0,0,0,1,2,2,2,5,5,6,6,9` | \(u^6/540\) |

To see why these coefficients survive every gadget, group edge inclusion–exclusion by the selected **core** edges. A core component of size \(j\) forces its \(j\) roots to one color. With no internal gadget edges selected, its contribution is \(u^{-j(r-1)}/(1-q^j)\); selecting any internal edge reduces the pole order. Thus a core forest with \(s\) selected edges and component sizes \(j_1,\ldots,j_{n-s}\) contributes, after normalization by \(u^{nr}\), a leading term of \((-1)^s u^s/\prod_i j_i\). Its entire contribution depends only on those sizes and \(R\).

Enumeration of all core edge subsets gave identical component-partition counts below \(s=3\) and \(s=6\), respectively, so those contributions cancel exactly. At the first differing size, the signed sums for \(A-B\) were
\[
-\left(-\frac18+\frac26-\frac14\right)=\frac1{24},
\qquad
-\frac4{27}+\frac8{24}-\frac4{16}-\frac4{20}+\frac4{15}=\frac1{540}.
\]
This rules out the proposed cancellation for every eligible core pair in the specified range. Conjecture 2.11 remains open.
