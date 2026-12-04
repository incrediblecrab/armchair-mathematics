REPORT:

**No counterexample was found.** In every odd dimension, for every admissible three-block profile with endpoint span \(g=\max d-\min d\le336\), the only simultaneous zero of the two moment sums was \(n=11\), with endpoints \((1,3,5)\). Its raw moments are exactly \((m_0,\ldots,m_4)=(0,0,0,0,0)\), but the blocks and their reflections cover all weights \(0,\ldots,11\). The profile is constant and does not count.

| Additional search | Exact result |
|---|---|
| All block positions, every odd \(8193\le n\le19861\) | None of the 393,026,008,063,625 admissible triples had even the first moment sum zero. |
| \(n=4t^2-1\), \(3\mid t\), \(48\le t\le900\), one endpoint \(2t^2-t\) | None of the 79,388,633,779,206 admissible triples had the other two first-moment contributions cancel. |
| \(n=60t+27\), \(137\le t\le1024\), two endpoints four apart | Across 15,472,512 fixed pairs, no eliminant had zero leading coefficient or a square discriminant. |
| Three offsets from \(\{0,2^p,2^q,2^p+2^q\}\), \(1\le p<q\le10\) | All 171 distinct translated patterns were exhausted in every odd dimension. Only the constant profile passed. |

The span-\(336\) result has **no dimension cutoff**. Write the endpoints as \(N/2-s-r\) for \(r\in\{0,m,g\}\), and put \(a=4s^2,\ b=4(s+m)^2,\ c=4(s+g)^2\). At a joint zero, comparing the binomial weights at offsets \(0\) and \(m\) forces \(s<9g/2\) and \(3N^2-(a+b+2)N+(a+b-c)c<0\). These inequalities leave finite ranges; a modular sieve left 476,609 integer cases across spans \(4\) through \(336\), and exact integer testing gave the single constant solution above.

A nonconstant joint zero would certify \(\delta(F)\ge5\): reflection cancels centered moments of orders \(0,2,4\), and the two tested sums give orders \(1,3\) after multiplication by \(2/N\). The three-block hypothesis looks unpromising, but larger spans in untested dimensions remain open. The evidence is consistent with Conjecture 1.1, not a proof of it.
