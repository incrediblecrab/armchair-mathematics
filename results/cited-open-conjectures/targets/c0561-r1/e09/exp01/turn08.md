REPORT:
**The charging inequality holds for every compatible pair:** \(D(L)+D(U)\ge 42m\). A solver-free integer replay certified
\[
42m-D(L)-D(U)\le \frac{3\cdot5+6\cdot1}{5040}=\frac1{240}.
\]
The left side is an integer, so it is at most zero. This rules out a violating pair without using the previously reported \(b\)- or \(t\)-bounds.

The replay split the nine ordinary coordinates as \(6+3\), keeping the distinguished \(L/U\) coordinate outside. It checked 268,989 six-point cases representing all 7,828,354 labeled antichains. At each inside rank \(0,1,2,3\), it enumerated all 65,536 outside shattering patterns and their admissible marks; the maximum residual was zero at every rank. The only positive residuals, in units of \(1/5040\), were **5** for an upper fiber with one of the three ordinary outside coordinates present, and **1** for a shared five-face correction at outside rank three. Their multiplicities after averaging are respectively 3 and 6. The rank-weight identities held exactly.

**Consequence for Conjecture 1.1:** applying the inequality to the two disjoint fiber pairs in the eleven-point argument pays \(2\cdot42=84\) per commonly shattered four-set, closing the reported twenty-unit gap. The resulting total rank weights are \((1,10,44,110,165,132,0)\), whose partial sums through rank six are exactly \(\binom{11}{j}\). The stated exact-fiber transfer therefore gives \(|\mathcal F|\le\binom n6\) for every \(n\ge12\), including the bound **5,005** at \(n=15\). This settles the \(d=6\) case, not the conjecture in general.
