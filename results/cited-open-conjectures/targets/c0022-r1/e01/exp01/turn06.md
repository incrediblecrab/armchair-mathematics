REPORT:

**No counterexample was found.** I tested every odd \(k>1\) with \(\operatorname{ord}_k(2)\le 25\): 219 subgroup orders, each with a base graph and a parity double. Exact neighbor counts on the BFS layers certified 78 bases and 29 doubles as distance-regular. Of these, 11 had diameter at least five, the first diameter where an interior distance can beat both endpoints. Ten had their unique maximum at \(d\); the order-23 double had its unique maximum at \(d-1\).

**Exact certificate for the order-23 double.** Take \(F=\mathbb F_2[z]/(z^{11}+z^2+1)\), \(H=\langle z^{89}\rangle\), and join \((x,p)\) to \((x+h,1-p)\) for \(h\in H\). The character sums on the 89 nonzero \(H\)-cosets were \(-9,-1,7\), occurring \(11,56,22\) times respectively, so the double has \(\theta_1=9\). The computed intersection array was
\[
\{23,22,21,20,3,2,1;\;1,2,3,20,21,22,23\}.
\]
The cosine recurrence gives
\[
(u_0,\ldots,u_7)=\frac1{253}(253,99,29,3,-3,-29,-99,-253),
\qquad
(R_4,R_5,R_6,R_7)=\left(\frac{77}{8},\frac{1925}{141},\frac{63}{4},\frac{343}{23}\right).
\]
Thus distance 6 beats 7, but distance 5, the better interior competitor, beats neither. Its signed gaps against 6 and 7 are respectively \(-1352/253\) and \(-1168/253\).

The order-23 lead also failed to extend: in the order-\(23^2\) double, two vertices at distance 4 from the origin had **20 and 4** neighbors in layer 3, ruling out distance-regularity. Among all 51 primes \(k\le1023\) with \(\operatorname{ord}_k(2)=(k-1)/2\), the minimum-support design test excluded both graphs for every prime except 7 and 23, already covered by BFS. Across odd \(3\le k\le65535\), the combined tests ruled out a counterexample for 7,553 orders and left 25,214 unresolved, beginning at \(k=87\). The tested family supports the endpoint conjecture but does not settle it.
