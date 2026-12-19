REPORT:

**The specified \(s=17\) chart family has maximum clique size exactly 1.** All 238 candidates at each of the 17 positions satisfied Definition 2.16. Of the \( \binom{17}{2}238^2=7{,}703{,}584\) cross-position pairs, every one repeated an ordered output pair. Thus this family contains no \(\mathrm{MOAS}(17,2)\), let alone the \(\mathrm{MOAS}(17,17)\) needed for a counterexample.

The exact test recorded, for each array, the unordered pairs of distinct off-diagonal cells with equal entries. For every two candidates at different positions, those records intersected: the same two cells agreed in both arrays. This violates Definition 2.17 before even checking the forbidden outputs.

At positions \(0,\infty\), the best mixed-exponent pair realized **257 of 272** required outputs, versus 182 for \((1,1)\) and 242 for \((7,7)\). Its deficit has an explicit witness. Write \(\mathbb F_{16}=\mathbb F_2[\alpha]/(\alpha^4+\alpha+1)\), keeping field label \(0\) distinct from the paper’s zero symbol. Take \((i,e,t,a)=(0,1,0,\alpha)\) and \((\infty,7,0,\alpha^7)\). For every \(y\in\mathbb F_{16}^{\times}\), the two cells \((0,y)\) and \((\infty,\alpha y)\) both give the ordered output \((y,\alpha y)\). These 15 distinct repetitions account for the entire deficit. The chart hypothesis is ruled out; Payne’s conjecture remains unresolved.
