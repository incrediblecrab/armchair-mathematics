REPORT:
**\(g(D(26,7))=30\).** Asymmetric interiors bypass the symmetric-interior obstruction. This parameter pair is not a counterexample to Conjecture 1.

**Cycle certificate.** Start at the all-zero edge of \(\Lambda_{26,7}\) and use this increment sequence twice:
```text
1 4 2 5 5 2 4 6 5 4 4 1 6 5 2
```
Alternate endpoints continuously: the first copy starts on the left, the second on the right. At each move, add the increment to coordinate \(0\) modulo \(7\), hold the opposite endpoint fixed, and solve (1) for coordinates \(2\) through \(26\) in order, copying \(l_2\) to \(l_1\) immediately and keeping \(r_1=0\). Both endpoints returned to zero. The 30 moved-to vertices were distinct with side labels, with **zero cyclic backtracks and all \(30\cdot25=750\) incidence residuals zero**. This gives a 30-cycle, attaining the paper’s lower bound.

The three cells were \((2,1,5,2,5)\), \((1,5,4,6,4)\), and \((2,6,4,5,4)\). They share \((S,P)=(1,2)\); their products are \(2,4,1\), summing to zero modulo \(7\). The independent transfer trace was \(x^{15}\) over \(\mathbb F_7\).

Of 6,246 ordered interior triples, 1,470 admitted boundary pairs. Their 2,694 labeled completions gave **288 zero sums** and 401 of each nonzero residue. Of the 288 hits, 216 used a singular interface, and none used one common symmetric interior. The five-edge substitution itself succeeds; no unrestricted split was needed.
