REPORT:

**The unequal crown blow-up family contains no counterexample.** For every allowed \(h,k,a,b\), writing \(s=a+b\) and \(T=k+hs\), the exact bounds are
\[
\frac{s^2}{T}<R-(\lambda_2+1)<h(2h-1)\frac{s^2}{T}.
\]
Thus at fixed \(h\), the gap has order \(s^2/T\), uniformly over all imbalances. It approaches zero for fixed \(s\) and growing \(k\), but grows linearly in \(s\) when \(k=O(s)\).

**Randić bound.** The degrees are \(T-1,T-1+\delta,T-1-\delta\), where \(\delta=a-b\). For any edge with endpoint degrees \(d,e\), the relative difference \(|d-e|/(d+e)\) is at most \(\delta/(T-1)\), attained at the two extreme degrees. Hence
\[
\frac{1/\sqrt{de}}{(1/d+1/e)/2}
=\sqrt{1-\left(\frac{d-e}{d+e}\right)^2}
>1-\frac{s^2}{T^2},
\]
since \(\delta/(T-1)<s/T\). The denominator sums over edges to \(n/2=T\), so \(T-s^2/T<R\le T\).

**Spectral bound.** The characteristic polynomials of the shifted quotients \(D+C\) and \(D-C\) are, respectively,
\[
x\big[(x-T)(x-s)-h\delta^2\big],\qquad
xq(x),\quad q(x)=x^2+((h-1)s-k)x-(2h-1)ks.
\]
The even quadratic is negative at both \(s\) and \(T\), so its roots lie below \(s\) and above \(T\), respectively. The other shifted modes contribute only \(0\) and \(s\): vectors summing to zero inside a clique give \(0\), and differences between repeated index pairs give two-by-two blocks of trace \(s\) and determinant zero.

Let \(r\) be the positive root of \(q\). Since \(q(k)=-hks<0\) and \(q(T)=h(2h-1)s^2>0\), we have \(k<r<T\) and \(\lambda_2+1=\max(s,r)\). Subtracting \(q(r)\) from \(q(T)\) gives the exact deficit
\[
T-r=\frac{h(2h-1)s^2}{r+(2h-1)s}.
\]
The denominator lies strictly between \(T\) and \(3T\). Since \(h(2h-1)\ge6\), this gives \(T-r>2s^2/T\); also \(T-s>2s^2/T\) because \(T>2s\). Both spectral candidates therefore fall below \(R\) by more than \(s^2/T\). The upper gap bound follows from \(R\le T\) and \(\lambda_2+1\ge r\).

This excludes the entire proposed family, not just a finite parameter range; it does not settle the conjecture for other graphs.
