REPORT: **Neither fractional reciprocal pencil yields a counterexample.** The signed Euler characteristic is nonnegative for \(D=x\alpha+y\beta/q\), with nonnegative integers \(x,y\) not both zero, on both proposed families. This rules out these pencils, not other divisors on the same matroids.

I verified the proposed formula
\[
S(x,y)=(-1)^d\chi_M([L_D^{-1}])
=\sum_{j=0}^d\mu_j\binom{x-1}{d-j}\binom{y/q+j-1}{j}.
\]
In rank four, the Euler characteristic computed by blowing up the point centers and then the line centers minus this sum simplified **identically to zero** for ordinary truncations, and also for the principal projection with \((h,m)=(4,5)\).

There is an all-rank justification for using the formula here. Write \(\beta=\sum_{F\not\ni e}x_F\). For \(g_M(b)=\chi(W_L,b\beta)\), the boundary divisor exact sequence computes \(g_M(b)-g_M(b-1)\) by inclusion-exclusion over flags avoiding \(e\). On a flag stratum, \(\beta\) pulls back from the restriction to its smallest flat \(F\); the other factors have structure-sheaf Euler characteristic one. Grouping by \(F\) gives weights satisfying \(\sum_{F\supseteq G}w_F=1\) for each nonempty \(G\) avoiding \(e\). Hence, inductively, the coefficient of \(\binom{b-1}{j-1}\) in the difference is the sum of absolute Möbius numbers over rank-\(j\) flats avoiding \(e\), exactly the deconed characteristic coefficient \(\mu_j\). Since \(g_M(0)=1\), this gives \(g_M(b)=\sum_j\mu_j\binom bj\). Taking a generic \(\alpha\)-hyperplane section truncates the matroid and drops its last reduced coefficient. The binomial difference identity then gives the displayed mixed formula, with polynomial evaluation at \(b=-y/q\) justified by (1.4).

For \(x\ge1\), every summand is nonnegative. For \(x=0\), put \(c=y/q\) and \(T_j=\mu_j\binom{c+j-1}{j}\). The alternating sum ends with \(+T_d\), so increasing magnitudes suffice. Here \(T_1\ge T_0\) since \(\mu_1\ge q\). For \(j\ge2\), log-concavity bounds \(\mu_{j-1}/\mu_j\) by \(\mu_{d-1}/\mu_d\), while \((c+j-1)/j>1/2\).

- **Principal projections, \(h\ge4\):** Summing the reciprocal geometric progressions gives the exact terminal ratio
  \[
  \frac{\mu_{d-1}}{\mu_d}
  =\frac{1+q^{-(h-1)}-(q+1)q^{-(m-1)}}{q^2-1}
  \le \frac38.
  \]
  Thus adjacent terms pair nonnegatively. Independent flat-lattice computations at \(q=2\) gave \(S(0,1)=189,5195,5735\) for \((h,m)=(4,5),(4,6),(5,6)\), respectively.
- **Ordinary rank-four truncations:** Adjoining a variable decreases \(e_2/e_3\), since \(e_2^2\ge e_1e_3\). For \(q\ge3\) the terminal ratio is therefore at most \((q^2+q+1)/q^3\le13/27\); for \(q=2,n\ge5\) it is at most \(280/960=7/24\). Both bounds give the same pairing. The exception \(q=2,n=4\) has ratio \(7/8\), but direct evaluation with \(\mu=(1,14,56,64)\) gives
  \[
  S(0,1+t)=5+\frac{29}{3}t+5t^2+\frac43t^3>0
  \qquad(t=y-1\ge0).
  \]

Thus even the exceptional case where the ratio test is insufficient has positive signed Euler characteristic throughout the proposed range.
