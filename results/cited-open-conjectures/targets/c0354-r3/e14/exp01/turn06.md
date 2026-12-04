REPORT:
**No counterexample at \(H=14\).** For every \(p,q\ge1\) with \(n=p+q+14\), the exact bounds rule out a pin-free shifted family of cardinality strictly greater than the best product \(P\). A pin forces containment in a product split, and shifting preserves cardinality and both defining properties. Thus product optimality holds at this slack; the computation does not settle the conjecture at other slacks.

By symmetry take \(p\le q\). The paper’s equation (1.1) handles \(p=1\), and the interior-weight bound gives \(W_{14}(p+q)<P\) for \(q\ge10080\). Of the **50,788,081** remaining parameter pairs, 16,348 survived the raw weight bound, 6,508 survived the fixed-slice bounds, and 317 survived conditioning on the first occupied profile with \(a+b\in\{5,6\}\), including the case where none was occupied.

For **all 317** final pairs, an integer conflict-clique cover gave an upper bound *equal* to the size of an explicit pin-free family. Writing \(S(d,r)=\sum_{j=0}^r\binom dj\) and \(P_i=S(p+2i,i)S(q+14-2i,7-i)\), the exact pin-free maximum in each case was
\[
\max_{0\le i\le7}\left(P_i-\binom pi\binom q{7-i}\right)\le P=\max_{0\le i\le7}P_i.
\]
The lower witness takes split \(i\) and deletes its pin profile. Every occupied profile pair, including diagonals, was checked for both intersection and common omissions. Five of the 317 pairs tied \(P\): \((2,2),(2,3),(2,4),(2,5),(3,3)\). None exceeded it.

**Closest strict near-miss:** at \((n,p,q)=(21,3,4)\), take all sets omitting at most three points of \([9]\) and containing at most four points outside \([9]\). Delete the single set \(\{4,5,6,7,8,9,18,19,20,21\}\). Any two retained sets share at least \(9-2\cdot3=3\) points in \([9]\) and omit at least \(12-2\cdot4=4\) common points outside it. The resulting size is \(130\cdot794-1=\mathbf{103219}\), the certified pin-free maximum; the best product over all splits is **103220**.
