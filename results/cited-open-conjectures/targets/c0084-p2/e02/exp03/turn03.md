REPORT:

**The proposed affine \(\widetilde A_2\) family has no counterexample for any \(m\ge2\).** In fact, for these tops, \(q_{w_m}(x)=0\) implies \(q_{w_m}(z)=0\) for every \(x\le z\le w_m\), even without requiring \(x\in M_J\).

I tested for an upward reflection edge from defect zero to positive defect in the **full** interval. For each pair \(i<j\), put \(s=u_i+u_j\). Its contribution to \(d_{w_m}(u)\) is the number of integers congruent to \(u_j\bmod 3\) in
\[
[\max(L_i,s-U),\,\min(U,s-L_j)],
\qquad L=(3-3m,3-3m,6-3m),\quad U=1+3m.
\]
Writing the reflected coordinates as \(y_i=u_j+3k,\ y_j=u_i-3k\), I imposed \(y\) in the box, \(d_{w_m}(u)=4m-1\), and \(d_{w_m}(y)\ge4m\). The upward condition is \(y_i>u_i\) for \(k\ge0\), and \(y_i<u_i\) for \(k<0\).

**Exact integer projection:** all 18 cases (six window residue permutations times three reflected pairs) were empty with \(m\ge2\) unbounded. This rules out a positive vertex anywhere above a zero: a saturated Bruhat chain to such a vertex would contain a first zero-to-positive edge.

There are exactly \(8m-2\) zero-defect vertices in \(M_J\cap I_{w_m}\). All have maximum defect **zero** on their upper interval; none needs an eligible neighbor to detect positivity. This excludes the entire proposed family, not the general assertion.
