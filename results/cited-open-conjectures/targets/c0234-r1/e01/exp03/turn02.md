REPORT:

**The growing-exception hypothesis holds for every \(s\ge1\); it does not give a counterexample to Conjecture 1.** For \(q=4\), \(H=2s\), \(n=16^s-2s-1\), and \(k=2n-4\), any profile certifying girth \(2n\) must differ from every constant background at more than \(H\) sites.

To reproduce the certificate, normalize the background to \(1\): dividing all weights by \(b\) multiplies the \(j\)-matching sum by \(b^{-j}\), preserving its vanishing. Mark exactly \(H\) sites, padding with unchanged sites if necessary. At \(z=t+t^{-1}\), exact Laurent-polynomial multiplication verified for all three nonzero \(\mathbb F_4\) weights that, in the basis \((t,1),(t^{-1},1)\), an unmarked stretch of length \(d\) contributes \(\operatorname{diag}(t^d,t^{-d})\), while a marked factor \(zT(e)\) becomes
\[
\begin{pmatrix}t^2+e&e-1\\e-1&t^{-2}+e\end{pmatrix}.
\]
Thus the trace \(z^H P_e(z)\) has at most \(\operatorname{tr}\bigl(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\bigr)^H=3^H+1=9^s+1\) terms before cancellation, counting closed matrix-index paths over the integers. The target \(z^{n+H}\), by contrast, has **every** exponent \(n+H-2j\) for \(0\le j\le n+H\): \(n+H=2^{4s}-1\) has all binary digits set, so every binomial coefficient is odd. At least \(16^s-9^s-1>0\) target exponents are therefore missing. For \(s=1,\ldots,6\), the certified deficits are \(6,174,3366,58974,989526,16245774\).

At the first parameter, \((k,q)=(22,4)\), direct enumeration of cycle matchings independently found **zero successes** among the \(1,26,312\) normalized profiles with respectively \(0,1,2\) exceptions. Their exact minimum numbers of missing target exponents were \(12,10,8\). The obstruction rules out every fixed exception cap eventually, but it does not exclude unrestricted profiles at any of these parameters.
