REPORT:

**No counterexample was found.** Write \(q=\ell-1\) and \(B=(k-1)q+\lceil q/2\rceil\). At \(N=B\), the two-threshold-cap family is excluded for every \(4\le q\le15\) and \(k\ge7\). At \(N=B-1\), a single periodic choice of thresholds gives an avoiding colouring for every \(k\ge3\) and \(q\ge3\). Thus a counterexample to Conjecture 4.13 would have to be **upward**: the actual Ramsey number would have to exceed \(B\).

**Exact search.** At \(q=4,k=7\), enumeration covered all 609,961 threshold-array pairs at each offset. On 26 vertices, 598,286 pairs avoided the red cycle, but their minimum longest blue alternating path was **5**. On 25 vertices, 607,652 avoided the red cycle and **322** also avoided the blue \(\mathrm{AP}_5\). The exclusion transfers to every \(k\ge7\): the red gap tests are unchanged, and any blue zigzag longer than \(q\) lies in the union of the two boundary windows. SAT searches excluded all target profiles through \(q=15\), using maximal-cap normalization for the last two rows. At \(q=16\), the normalized profiles \((p,h)=(14,12),(14,13)\) remain **unknown**, not excluded. The subfamily with at most two threshold values per normalized cap was excluded for \(3\le q\le48\): only 299 of 5,606,814,903 multiset pairs survived the clique inequalities, and each forces an ordered blue path regardless of cap order.

**Rebuildable \(B-1\) construction.** Write \(q=2r+1+e\), where \(e\in\{0,1\}\) and \(r\ge1\). In the question’s threshold colouring take
\[
s=r,\qquad p=2r+1,\qquad h=2r-1,\qquad
c_i=\begin{cases}1&i\text{ odd}\\r+2&i\text{ even},\end{cases}
\qquad
d_y=\begin{cases}0&y\text{ odd}\\r+1&y\text{ even}.\end{cases}
\]
Call odd-depth cap vertices *low* and even-depth ones *high*, counting from the outside. Cross-cap edges are blue exactly between two lows. The blue middle-neighbour counts for low and high vertices are respectively \((e,r+1+e)\) on the left and \((1+e,r+2+e)\) on the right. Direct computation gave **zero red closing pairs and longest ordered blue path exactly \(q\)** for all 310 cases \(3\le q\le64,\ 3\le k\le7\).

The certificate extends beyond the computed range:

1. **Red cycles.** A red increasing \(k\)-path has all its interior vertices in the middle, with consecutive interior vertices at least \(q\) apart. Hence its endpoints must satisfy \(c+d\le r+1\), using \(c=p+1\) as a lower bound for a middle left endpoint and \(d=h+1\) for a middle right endpoint. Either middle endpoint makes the inequality impossible; two cap endpoints satisfying it have a blue closing edge.
2. **Blue paths meeting one cap.** If all selected cap vertices are high, their number plus the largest available middle neighbourhood is at most \(q\) on either side. Otherwise let \(x\) selected highs precede the first selected low in cap-depth order. At least \(x\) lows were skipped. If more than \(x\) middle vertices are used, the \((x+1)\)-st farthest selected middle vertex must be adjacent to that low, by the alternating order. Thus the length is at most \(p+e\) on the left or \(h+1+e\) on the right, both at most \(q\). A middle-only path also has length at most \(q\), since its first edge spans fewer than \(q\) positions.
3. **Blue paths meeting both caps.** The initial cross-cap edges use only lows. If this prefix ends at the \(a\)-th selected left low, it has length \(2a-1\) and has reached depth at least \(2a-1\). At most \(p-(2a-1)+e\) vertices can follow. If it ends at the \(a\)-th right low, its length is \(2a\) and at most \(h-(2a-1)+1+e\) can follow. Both totals are \(q\). The left cap and its first \(e\) middle neighbours form a blue \(q\)-clique, so the score is exactly \(q\).

For \(q=1,2\), the ordinary blue band \(j-i<q\) on \((k-1)q=B-1\) vertices gives the same lower bound. The threshold family therefore attains the conjectured lower bound throughout, but provides no evidence that the unrestricted upper bound fails.
