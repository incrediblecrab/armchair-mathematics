REPORT:
**All four parameters fail.** The same two messages produce distinct even centers with a common odd neighbor for every \(r\). Thus the proposed construction gives no counterexample to the conjecture.

Start with \(1,\ldots,34\). For the first message swap \(1,2\); for the second swap \(13,14\). Their only nonzero digits are \(d_2=1\) and \(d_{14}=1\), respectively. The slot ranks coincide: \(r^{14}\equiv r^2\pmod{630}\), since each listed \(r\) is a unit and \(r^{12}\equiv1\) modulo each of \(2,9,5,7\).

The table specifies the doubly covered word \(g\): place \(35,36\) at the indicated **one-based positions** and fill the remaining positions in increasing order.

| \(r\) | Common rank (zero-based) | Position of \(35\) | Position of \(36\) | Inversions of \(g\) | \(t\), swapping the positions of \(13,14\) |
|---:|---:|---:|---:|---:|:---|
| 11 | 121 | 4 | 24 | 43 | \((14\,15)\) |
| 13 | 169 | 11 | 6 | 55 | \((15\,16)\) |
| 17 | 289 | 21 | 10 | 41 | \((14\,15)\) |
| 19 | 361 | 13 | 21 | 37 | \((14\,15)\) |

In the paper’s left-to-right convention, left multiplication swaps **positions**, so the encoded centers are \(e_1=(1\,2)g\) and \(e_2=tg\). Each has the required message and slot rank, and each is even because \(g\) is odd. They differ in four positions, and the explicit duplicate product is
\[
(1\,2)e_1=g=t e_2.
\]
No parameter survives to the SAT stage. This rules out the four proposed complements, not an unrestricted tiling of \(S_{36}\).
