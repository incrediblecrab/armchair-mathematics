REPORT:

**No counterexample.** For ten-point hosts at every composite order from 25 through 40, the search checked 797 normalized host cases and 66,948 choices of the six free coordinates \(Q\). Of those choices, 1,281 had at least seven shifts through \(Q\), but none admitted seven marks passing even the singleton-pair tests. The proposed 1,088 omissions therefore never materialized.

**The same 17-pattern construction fails at every cyclic order and every host size \(d\ge4\).** The exact graph enumeration covered 131 isomorphism classes, accounting for all \(\binom{21}{9}=293{,}930\) labeled graphs. A disjoint-edge union \(R\) forces the entire host \(Q\cup R\), since it has size \(d\). Every graph required at least seven hosts through \(Q\): distinct four-mark unions require distinct hosts, and a mark absent from all those unions needs at least two additional hosts to meet the other six marks. Every graph also had two forced unions differing by one mark, so some shift \(s\) satisfies \(|D\setminus(D+s)|=1\).

To see why the remaining check is finite, normalize one forced host to \(D\). For \(d>4\), let \(T=\{t:Q\subseteq D+t\}\), \(A=Q-T\subseteq D\), and \(H=\operatorname{Stab}(A)\). Kneser’s inequality gives \(|T+H|\le |H|+4\). Since \(|T|\ge7\), orders \(|H|\le3\) are impossible. Order four forces \(|T+H|=8\) and \(|A|=d\), making \(D=A\) periodic, contrary to the one-mark exchange. Thus \(|H|\ge5\), and the inequality forces \(T\subseteq H\). Consequently \(A=Q+H\) lies in every host through \(Q\). For \(d=4\), take \(A=\varnothing\) directly.

Removing \(A\) leaves a host \(E\) of size \(e\le4\) and exactly \(e+3\) outside marks. The exchange along \(s\) leaves one partial run and otherwise only full or empty \(s\)-cycles. For a single run, each mark has at most \(2(e-1)\) possible partners. Meeting the other \(e+2\) marks forces \(e=4\) and equality, so the marks form a whole seven-cycle. With a full cycle present, \(E\) must be a full two- or three-cycle plus one singleton. The marks then need at least three cosets, pairwise separated by the same offset up to sign, forcing a triangle of cosets.

These were all the residual checks. An outside pair was eligible as a pattern edge only if the union of **all** translates containing it covered every outside mark.

| Residual host \(E\) | Outside-mark placements | Eligible outside edges | Upper bound on total edges |
|---|---:|---:|---:|
| \(\{0,1,3\}\pmod 6\) | 1 | 0 | 6 |
| \(\{0,1,2,3\}\pmod 7\) | 1 | 0 | 0 |
| \(\{0,1,3,6\}\pmod 9\) | 36 | 0 | 0 |

All three bounds fall short of the required nine edges. This rules out the hypothesis, not other omission families; the general density conjecture remains unresolved here.
