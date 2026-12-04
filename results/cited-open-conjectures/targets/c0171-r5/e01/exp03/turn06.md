REPORT:

**No counterexample. The two-permutation hypothesis is ruled out:** every permitted cyclic thinning and coordinate stretch satisfies \(R\ge\mathrm{rad}\), with equality only for cycles. With arbitrarily many permutations, the exact bounds also exclude counterexamples through maximum degree \(256\). This supports the statement but does not prove it for general graphs.

The exhaustive search covered **23,116** two-permutation instances with all directions retained through \(d=8\), and **39,691** cyclic thinning instances through \(d=5\), after permutation symmetries. Each stretchable direction was optimized exactly: lengths \(1\) and \(2\) suffice because the subsequent slope is \(m_i/2-1\ge0\). Stretching strictly improved 556 thinning instances, but none reached a negative gap. The smallest noncycle gap among the thinnings was
\[
\frac7{\sqrt6}+\frac2{\sqrt3}+\frac1{\sqrt2}-4>0.
\]
One attaining graph has edges \(0\!-\!1,1\!-\!3,0\!-\!4,3\!-\!7,0\!-\!8,3\!-\!11,8\!-\!12,4\!-\!12,12\!-\!14,11\!-\!15\). It has seven degree-\((2,3)\) edges, two \((1,3)\), and one \((1,2)\). Its radius is exactly \(4\): each four-bit mask has its complement present, and every mask is reachable from zero by a monotone path.

**Why larger two-permutation examples cannot work.** Put \(D=\sum_iL_i=\mathrm{rad}\), by the same complement and monotone-path certificate. In the expanded cube, the first chain and its complement specify a potential cycle \(B\) of length \(2D\). Put \(k=n-2D\). If \(k=0\), cyclicity forces the graph to be that cycle. Otherwise \(k\ge2\) by antipodality. For \(D\ge4\), every exterior vertex has at most two potential neighbors on \(B\), and the two-permutation core has maximum degree at most four. At most \(k+1\) cycle edges are missing: except for one edge at the top, each missing incoming edge requires a distinct exterior parent edge, and complement symmetry allows at most \(k\) in that orientation.

If \(s\) exterior vertices are leaves, there are consequently at most \(k+2+s\) leaves in total. The base vertices of degree at least three have at most \(3(2k-s)\) incident edge ends, and exterior nonleaves have at most \(4(k-s)\). Thus, directly from the definition of \(R\),
\[
n-2R=\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2
\le \frac{k+2+s}{4}+\frac{10k-7s}{22}
\le \frac{21k}{22}.
\]
Here a leaf edge contributes at most \(1/4\), and a nonleaf edge contributes at most \((1/\sqrt2-1/2)^2<1/22\). Hence **\(R-\mathrm{rad}\ge k/44>0\)**. The smaller dimensions are covered by enumeration.

For arbitrary numbers of chains with \(D\ge4\), the degree-banded computation, using rationally checked LP bounds, gave \(R-\mathrm{rad}\ge (2327927223091/39750000000000)\,k\) for \(3\le\Delta\le256\). Higher-degree many-chain cores remain unresolved.
