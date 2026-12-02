REPORT:

**No seed passes the proposed splice test at \(m=4\) or \(m=5\).** At order 9, minimality alone rules out every seed with the prescribed degrees. At order 11, the remaining cases are excluded once every heavy arc must have a two-vertex separator avoiding the root \(p\).

| Seed order | Heavy-forest orbits | Ruled out even allowing \(p\) in separators | Additional orbits ruled out by requiring avoidance | Checked RUP additions |
|---:|---:|---:|---:|---:|
| 9 | 71 | 71 | 0 | 6,879 |
| 11 | 307 | 256 | 51 | 2,359,032 |

**Coverage.** Let \(A\) be the \(m\) vertices of degree \((3,4)\), in outdegree–indegree order. At least three arcs must leave \(A\): otherwise deleting their tails cuts the surviving vertices of \(A\) off from the rest. Balancing degrees on \(A\) gives \(h=m+\#(\text{arcs leaving }A)-\#(p\to A)\ge m\) heavy arcs. By the paper’s forest lemma, \(h\le 2m-1\). The enumeration covered every heavy forest in this range up to independent relabelling of its two degree classes.

For each heavy arc \(u\to v\), the exact test required a partition \(L,S,R\) with \(u\in L\), \(v\in R\), \(|S|=2\), and \(u\to v\) the sole arc from \(L\) to \(R\). All witnesses had to coexist in one digraph. The 51 stronger refutations imposed \(p\notin S\); they do **not** establish that those orbits lack an ordinary minimal seed.

No seed reached doubling, so there is no order-16 or order-20 candidate to certify. The specified splice criterion is exhausted at both parameters; the general \(k=3\) question remains unresolved.
