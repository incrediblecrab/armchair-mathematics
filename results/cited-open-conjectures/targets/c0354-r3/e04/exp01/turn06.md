REPORT:

**No counterexample exists at either \(H=n-p-q=8\) or \(H=10\).** For every positive \(p,q\) at these two slacks, the unrestricted maximum cardinality is exactly the best disjoint-product cardinality \(P\). The proposed search is exhausted at both slacks; this does not settle the conjecture for other \(H\).

| \(H\) | Profiles after boundary deletion | Cutoff in \(M=\max(p,q)\) | Pairs \(p\le q\) surviving the weight bound | Closed by exact clique covers |
|---:|---:|---:|---:|---:|
| 8 | 694 | 299 | 1,041 | 1,040 |
| 10 | 3,172 | 928 | 3,122 | 3,120 |

The reduction covers **all families**, not just products. Shifting preserves size and both constraints. For a fixed \(F\), the minimum intersection over left shifts of \(G\) is \(\max_t(|F\cap[t]|+|G\cap[t]|-t)\): process the elements of \(G\) in order, assigning each to an unused position outside \(F\) at or before its original position whenever possible. I checked the resulting compatibility test against every boundary profile, including self-pairs. In all 3,495 comparisons at \(H=8\) and 19,068 at \(H=10\), compatibility with a boundary profile was equivalent to membership in its split product. Thus only the boundary-deleted graph could give a strict win.

Writing \(s=H/2\), the total remaining weight was exactly \(W=\sum_{d<s}N_d\binom{p+q}{d}\), with \(N=(256,130,46,10)\) and \(N=(1024,562,232,67,12)\), respectively. At each listed cutoff, all forward differences through degree \(s\) of \(\binom{M+H}{s}-\sum_{d<s}N_d\binom{2M}{d}\) were nonnegative. Hence \(W\le P\) for every larger \(M\), not just up to a numerical search limit.

**Every surviving pair had an exact boundary-deleted optimum.** If \(P_i\) is the product cardinality at intersection-block size \(p+2i\), that optimum was
\[
\max_{0\le i\le s}\left(P_i-\binom pi\binom q{s-i}\right).
\]
The lower bound is the corresponding product with its boundary profile removed. Integral covers by cliques of mutually conflicting profiles matched it in all but three cases. Those three, \((H,p,q)=(8,1,1),(10,1,1),(10,1,2)\), were closed by Harris–Kleitman and Katona; their exact maxima were \(256,1024,1586\).

Near ties did not produce a gain. At \(H=8,\ (p,q)=(34,51)\), the two leading products differed by only \(396\) (\(1,143,818\) versus \(1,143,422\)), but the deleted optimum was just \(435,768\). At \(H=10,\ p=q=7\), two products tied at \(25,326\), while the deleted optimum was \(24,591\). At \(H=10,\ p=q=2\), deletion did retain the full \(2,046\), but never \(2,047\): this was an exact tie, not a counterexample.
