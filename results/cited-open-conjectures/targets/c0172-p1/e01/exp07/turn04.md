REPORT:
**No counterexample exists in the proposed family.** The exact sweep covered every nonempty simple dual-path cut of the bandwidth-three stack, for every \(n\ge4\), not just periodic \(\{2,3\}\)-step cuts. This rules out the hypothesis as a source of counterexamples; it does not settle Conjecture 1.4 for other near-triangulations.

The stack has vertices \(0,\ldots,n-1\) and edges \(ij\) for \(1\le |i-j|\le3\). Its cap faces are \((0,1,2)\) and \((n-3,n-2,n-1)\); the other faces are \((i,i+1,i+3)\) and \((i,i+2,i+3)\) for \(0\le i\le n-4\). Each cut deletes precisely the primal edges crossed by the dual path. The sweep checked vertex \(j\) when the color at \(j+3\) was appended, using only surviving neighbors and imposing no properness condition. It checked the last three vertices directly.

**Exact certificate:** Starting at \(n=6\), the unpruned search reached closure with **4,556** distinct pairs of a structural frontier and a labeled last-six color support. The last new pair appeared at \(n=13\). Of those pairs, **4,238** admitted a completed cut, and every one retained **at least 96 distinct labeled suffixes** after the final neighborhood checks. That minimum was attained. Since all successors of every reachable pair were checked, longer cuts cannot produce an empty support.

For \(n=4,5,6\), the exact minimum numbers of valid full maps were **24, 48, 96**, respectively. The four-rim wheel (\(n=5\), delete edge \(12\)) had **96** valid labeled maps and **zero** valid proper maps; one valid map in vertex order is \((0,0,1,2,3)\).
