REPORT:

**No counterexample occurs on the proposed \(A_6\) row.** For \(F_0\,38^N46^{N^2}\), the exact ratio \(M^2/(LR)\) is **strictly greater than \(10\)** for every integer \(N\ge0\) and tends to \(10\). More broadly, every tested common-vertex translation with extra powers chosen from \(\{0,N,N^2\}\) has ratio strictly greater than \(8/3\). That bound is sharp.

In the ordered seed \(T=(02,03,04,05,07,57)\), the first ray has Laurent center
\[
(0,\,3+N,\,-2+N^2,\,-4-N-N^2,\,-3-N,\,-5+N).
\]
Varying only the \(07\) exponent gives \((L,M,R)=(1444800,3066600,359000)\) at \(N=0\) and \((7454160,15741600,1907500)\) at \(N=1\). The determinant \(M^2-LR\) has degree \(28\). Its only real roots are \(-5,-4\), both double, and one simple root in each of
\[
(-1063/22,-918/19),\qquad(-331/7,-851/18).
\]

**Reproducible coefficient certificate.** Allow independent extra powers \(n,m\) on \(38,46\), translating the center by the exponents of \((bf/(de))^n(c/d)^m\). Write \(C_{-1}=L,C_0=M,C_1=R\). Ptolemy expansion gives
\[
C_s=\gamma_s\sum_{k=0}^7
\left[\sum_{i=0}^k\binom4{k-i}\binom{5+m}{i}\binom{7-i}{3+s}\right]
\left[
\binom{n+5}{2}\binom{n+3}{7-k}\binom{k+1}{5-s}
+\binom{n+5}{3}\binom{n+2}{7-k}\binom{k}{4-s}
\right],
\]
where \((\gamma_{-1},\gamma_0,\gamma_1)=(6,6,1)\) and out-of-range binomials vanish. The component bidegrees are \((5,5),(6,4),(7,3)\). Thus the mixed forward differences at \((0,0)\) through index \((12,8)\) give the entire binomial-basis expansion of \(M^2-10LR\): **116 coefficients are positive and one is zero**, with constant \(4{,}217{,}203{,}560{,}000\). This certifies the strict bound for all independent \(n,m\), not just the first ray.

**Scope of the exclusion.** Across all \(729\) assignments of \(0,N,N^2\) to the six factors \((18,28,36,38,46,68)\), there are \(35{,}325\) distinct assignment/common-vertex cases after projection to the active factors. Exact degree bounds and forward differences certified nonnegative binomial-basis coefficients of \(3M^2-8LR\) in every case, with positive constant. The ratio tends to \(8/3\) when all six extra powers equal \(N\) and the center is \(u+N(-1,-2,-2,-1,1,-2)\). At the originally specified weight \(\exp(04)+\exp(57)\), even **six independently chosen nonnegative extra powers** satisfy \(M^2/(LR)\ge20/3\).

This rules out the proposed amplification mechanism for this translated \(07\)-triple; it does not settle other centers or type \(A_6\) generally.
