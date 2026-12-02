REPORT:
**No counterexample exists at order 21.** The 1,205 rooted tree types of orders 1–10 yielded exactly 2,144,505 unordered branch multisets of total order 20. Attaching each multiset to a new vertex enumerates every 21-vertex tree exactly once: that vertex is the unique centroid because every branch has at most 10 vertices.

The global comparison of \(S_T(3)\bmod 998244353\) gave **2,142,219 distinct residues**. The only nonsingleton classes were 2,284 doubletons and one tripleton, giving 2,287 tied pairs. Of these, 2,204 had different centroid branch-size multisets. **All 2,287 pairs separated at \(q=243\)**: the product of their squared differences was \(756986374\bmod 998244353\).

The rooted coloring recurrence evaluates the stable specialization without truncating the palette, and every denominator \(1-q^j\), \(1\le j\le21\), was invertible at both evaluation points. Thus unequal residues certify unequal stable specializations. Together with the reported check through order 20, this pushes the first possible counterexample to **at least 22 vertices**; it does not prove Conjecture 2.11 in general.
