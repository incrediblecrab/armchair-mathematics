REPORT:
**No counterexample occurs in this family.** Normalizing every pairwise difference by its first nonzero coordinate gave exactly \(D=p+2\) directions for all 45 primes \(p\equiv1\pmod3\) up to 500. The gap above the conjectured \(p+1\) is always one.

The count is exact for every parameter. Write \(p=3k+1\), let \(H=\{h\in\mathbb F_p^\times:h^k=1\}\), and take \(A=\{0\}\cup\bigcup_{i=1}^3He_i\). Since \(|H|=k\), the set has \(p\) points; \(0,e_1,e_2,e_3\) certify nonplanarity by determinant \(1\). The complete normalized direction list is
\[
e_1,e_2,e_3,\qquad e_i-h e_j\quad(i<j,\ h\in H).
\]
Indeed, differences between axes give exactly the ratios \(H/H=H\). Different axis pairs have different supports, and within a pair the normalized vector determines \(h\). Thus \(D=3+3k=p+2\). At \(p=7\), for example, \(A=\{0,\pm e_1,\pm e_2,\pm e_3\}\) gives the three axes and the six directions \(e_i\pm e_j\).

The moment computation also matched exactly: \(\sum_{h\in H}h^j=0\) for \(1\le j<k\), while at \(j=k\) the sum is \(k\). Hence the first nonzero moment is \(k(X_1^k+X_2^k+X_3^k)\), with \(r=k\) and \(e=r+D-p-1=k+1\). The family therefore supports the conjecture and rules out a universal lower bound of \(p+3\); it does not by itself prove a lower bound for other sets.
