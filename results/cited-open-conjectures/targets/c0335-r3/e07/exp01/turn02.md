REPORT:

**No counterexample exists at \((n,\Delta)=(63,8)\).** Over all 63-vertex trees of actual maximum degree 8, the exact maximum of \(F_T(2/\rho(C))\) is **62**, attained only by \(C\) up to isomorphism. The unique runner-up in distance spectral radius is the depth-two tree \(S\) that splits the two-leaf deficit. Every deeper tree has strictly larger radius than \(S\).

Both trees can be rebuilt by giving a root eight children, then attaching leaves to those children in the counts below. The intervals are exact rational enclosures from the coordinate ratios for \(D^{40}\mathbf1\).

| Tree | Leaf counts | Distance spectral radius |
|---|---|---|
| \(C\) | \(7,7,7,7,7,7,7,5\) | \([217.532195347398,\ 217.532195347399]\) |
| \(S\) | \(7,7,7,7,7,7,6,6\) | \([217.597280133233,\ 217.597280133234]\) |

The interval for \(\rho(C)\) isolates the Perron root of its distance symmetry-quotient polynomial
\[
z^5-200z^4-3764z^3-10816z^2-4520z-496.
\]
Thus the gap to the nearest rival lies in \([0.065084785834,\ 0.065084785836]\).

**Exhaustion certificate.** Root each tree at its unique centroid, so every branch has at most 31 vertices. An edge with \(m\) descendants contributes \(m(63-m)\) to the unordered distance sum \(W\). Since \(\rho(T)\ge 2W/63\), every tree with \(W\ge6855\) already exceeds the upper endpoint for \(S\). Enumerating sorted child shapes under the remaining budget \(W\le6854\), with at most eight children at the root and seven elsewhere and requiring degree 8 to occur, left exactly nine trees. Their \(W\) values with multiplicity were \(6770,6772,6824,6828,6830,6830,6830,6832,6832\).

For those survivors, rational centroid messages evaluated \(F_T(t)\): from child triples \((a_i,b_i,c_i)\), set \(A=d+t-\sum_i a_i\), \(B=2-d+\sum_i b_i\), and return \((1/A,B/A,\sum_i c_i+B^2/A)\). The root’s third entry is \(F_T(t)\). At \(t=2/217.532195347399\), the largest value among the eight rivals was attained by \(S\) and was at most \(61.997909034732<62\). This rounds in the safe direction: \(t\le 2/\rho(C)\) and \(F_T\) is decreasing. At \(t=2/217.597280133234\), all seven survivors other than \(C,S\) were strictly below 62 as well, certifying the runner-up. The greater-depth hypothesis is therefore ruled out at this pair, not the conjecture generally.
