REPORT:

**No counterexample occurs among the 99 graphs tested.** For every \(4\le a\le36\) and \(b-a\in\{1,3,5\}\), the Ehrhart polynomial \(H_{a,b}\) has all \(a+b-1\) roots on \(R\), and every root is simple.

The midpoint value \(H_{a,b}(-1/2)\) was positive in every case and strictly decreased with \(a\) at each fixed offset. The smallest value occurred at \(K_{36,41}\):
\[
H_{36,41}(-1/2)=
\frac{121086077134988217661835562136093458625}
     {5444517870735015415413993718908291383296}.
\]

For each graph, I computed \(H(s)=\sum_h B_a(s,h)B_b(s,-h)\) using the stated integer recurrence. With \(n=(a+b-1)/2\), I interpolated \(H(s)=Q((2s+1)^2)\) exactly from \(s=0,\ldots,n\). The Sturm count on \((-\infty,0)\) was **exactly \(n\) distinct roots for every \(Q\)**: totals of \(660,693,726\) for offsets \(1,3,5\), respectively. Each negative root \(u\) gives the two roots \((-1\pm i\sqrt{-u})/2\) of \(H\).

Thus the midpoint-collision hypothesis is ruled out in the specified range. The result supports part (i) there; it does not settle the conjecture outside that range or test part (ii).
