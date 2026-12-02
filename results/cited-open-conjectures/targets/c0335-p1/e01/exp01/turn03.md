REPORT:

**No counterexample.** The complete tree \(C\) had strictly smaller distance spectral radius in all 8,616 admissible splits with \(L=b^{h+1}\le128\), up to exchanging halves. The same strict ordering held in all 43 targeted near-full tests, up to \(n=139{,}620{,}524{,}097\).

For the 20-vertex seed, \(T=(6,6)\) and \(C=(9,3)\), both with maximum degree \(4\). At \(z=2/63\), exact elimination gave
\[
F_T(z)=-\frac{236087}{2669444}<0,\qquad
F_C(z)=\frac{4825176070}{875082007643}>0.
\]
Thus \(\rho(C)<63<\rho(T)\): the proposed split goes in the opposite direction.

**The entire split-prefix family can also be ruled out.** Set \(z=2/\rho(T)\). The residual has the variational form
\[
F_X(z)+(n-1)=\max_x\left(2\tau_X^\top x-z\|x\|^2-
\sum_{uv\in E(X)}(x_u-x_v)^2\right).
\]
For \(T\), the maximizing vector is positive: by the stated inverse-distance identity it is a multiple of the distance Perron vector, and the multiple is positive since summing \((zI+L_T)x=\tau_T\) gives \(z\sum_v x_v=2\).

Take the two joined height-\(h\) halves as the base tree. Optimizing out one added leaf at a parent of value \(x\), including the parent’s degree change, contributes exactly \(1-\frac{z}{1+z}(1+x)^2\). Now sort the base values increasingly at each depth across both halves, with the first half listed first. The central edge cost is unchanged. Between successive depths, each parent occurs \(b\) times, so pairing the sorted parent and child lists minimizes the sum of squared edge differences. All base vertex terms are unchanged.

Finally, assign the added-leaf counts in **decreasing** order to the sorted boundary parents. This maximizes their contribution because \((1+x)^2\) increases on positive \(x\). Since \(b\mid a\), there is at most one partially filled parent; the sorted counts therefore produce exactly \(C=(L,a+c-L)\). Hence \(F_C(z)\ge F_T(z)=0\), and monotonicity gives \(\rho(C)\le\rho(T)\) for every admissible tuple. This rules out the hypothesis, not counterexamples outside this family.
