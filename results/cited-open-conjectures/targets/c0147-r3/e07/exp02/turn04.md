REPORT:

**No counterexample: this family is Schur-positive in every degree for every \(N\ge2\).** The predicted exponential cancellation is real, but its margin at \(d=4N\) is exactly \(+1\).

Write \([r]=(1-q^r)/(1-q)\), let \(L=\prod_{c\in\mu}[\operatorname{arm}(c)+2(\operatorname{leg}(c)+1)]\), and set \(\mu=(10N,3N)\), \(\lambda=(6N,6N,N)\). The exact all-degree certificate is
\[
C_N=[s_\lambda]\frac{J_\mu(x;q,q^2)}{(1-q)^{13N}}
=q^{4N}L\,
\frac{[N+1][2N+1][9N+3]}
     {[7N+1][3N+1][10N+3]}.
\]
The three denominator factors are precisely the factors of \(L\) at cells \((1,3N+1),(2,1),(1,1)\), respectively. After cancellation, \(C_N\) is \(q^{4N}\) times a product of \(13N\) positive \(q\)-integers. Its coefficients are positive exactly on
\[
4N\le d\le (109N^2+25N)/2-4N.
\]
In particular, the coefficients at \(4N-1,4N,4N+1\) are \(0,1,13N\). The proposed window formula actually holds through \(d=6N\).

**How to reproduce the certificate.** Put \(n=13N,\ b=3N\). At \(t=q^2\), the reproducing kernel of (2.1) with auxiliary alphabet \((1,z)\) has \(s_\theta(x)\)-coefficient \(s_\theta(1,q,z,qz)\). Expand this in the basis \(P_{(n-i,i)}(1,z)\), with coefficients \(f_{\theta,i}\). Then \(C_N/L=f_{\lambda,b}/f_{\mu,b}\): the Macdonald norm cancels, and monicity gives \([s_\mu]P_\mu=1\).

For \(D=(1-z)(1-qz)(1-z/q)\), the Schur alternant gives
\[
(1-z)D\,s_\theta(1,q,z,qz)\equiv A z^u\pmod{z^{b+1}},
\]
with \((A,u)=(q^{6N}[N+1],N)\) for \(\lambda\), and \((q^{3N}[7N+1],0)\) for \(\mu\). The two-variable row formula from Lemma 3.6 and the determinant shift then give, for \(0\le i\le b\),
\[
f_{\theta,i}-\frac{[n-2i+5]}{q[n-2i+3]}f_{\theta,i-1}
=A\,\mathbf1_{i\ge u},\qquad f_{\theta,-1}=0.
\]
Its solution is zero below \(u\), and otherwise
\[
f_{\theta,i}=A\,\frac{[i-u+1][n-i-u+3]}{q^{i-u}[n-2i+3]}.
\]
Taking the ratio at \(i=b\) gives the displayed certificate. The recurrence and ratio were checked symbolically with \(q^N\) indeterminate, not inferred from finite interpolation.

**Cancellation trend.** At \(N=8,d=32\), the exact signed sum is
\[
473104842592-506940546616+33835704025=1.
\]
With \(B_N=\binom{14N-1}{N}\) and \(x=1/14\), the componentwise limit is
\[
\frac{(U,V,W)}{B_N}\longrightarrow
\frac{\prod_{j\ge2}(1-x^j)^2}{(1-x)(1-x^2)}(1,1+x,x).
\]
Indeed, shifting the coefficient of \((1-q)^{-13N}\) down by \(j\) gives a ratio tending to \(x^j\), bounded by \(13^{-j}\); the remaining factors converge uniformly on \(|q|\le1/2\). Stirling’s formula gives the stated \(K E^N/\sqrt N\) scale. Thus the hypothesis identifies an exponentially close race, but the product certificate rules out a sign violation anywhere in this family. The general conjecture is not settled by this test.
