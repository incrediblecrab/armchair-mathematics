REPORT:

No counterexample. The stable-formula hypothesis works and gives a uniform result: for \(1\le m\le n\) and \(1\le t\le\lfloor m/2\rfloor\),
\[
[x^{m+n-t}](P_{m-1}P_{n+1}-P_mP_n)>0.
\]
At \(t=0\) the coefficient is zero. This excludes an upper tail of unbounded width, but does not settle Conjecture 1.3 outside that range.

**Exact computation.** RSK branching through \(s=50\) gave all 676 predicted equalities \([y^r]R_s=[y^r]F_s\) for \(2r\le s\). All 576 growth-bound checks passed; the smallest positive-degree bracket coefficient was \(11\), at \(m=n=4,r=1\). Direct convolution for \(2t+1\le m\le n\le49\) gave 9,500 positive coefficients and 1,225 zeros, all at \(t=0\). Independently summing squared hook-length dimensions at \(m=n=257,\ t=17\) gave
\[
[x^{497}](P_{256}P_{258}-P_{257}^2)
=410450414446168732033620557034804037657947503017506949544081955476368.
\]

**Why the stable formula is exact.** Put \(H_s=(1+p_1)^s\sum_i(-1)^ie_i\). For \(\mu\vdash r\) and \(k=s-r\ge\mu_1\), expanding Jacobi–Trudi along the first row and pairing with \(p_1^s\) gives
\[
f^{(k,\mu)}
=\sum_i(-1)^i\binom{s}{r-i}\langle p_1^{r-i}e_i,s_\mu\rangle
=\langle H_s,s_\mu\rangle.
\]
Thus RSK identifies \([y^r]R_s\) with the squared Hall norm of the degree-\(r\) part of \(H_s\) when \(s\ge2r\). This also holds at \(s=2r-1\): the only inadmissible \(\mu\) is \((r)\), and its Jacobi–Trudi determinant for \((r-1,r)\) vanishes. Using \(\sum_i(-1)^ie_i=\exp(-\sum_{j\ge1}p_j/j)\), power-sum orthogonality gives
\[
\sum_{r\ge0}y^r\|(H_s)_r\|^2
=(s!)^2[u^sv^s]\frac{\exp((1-y)(u+v)+yuv)}{1-y}=F_s(y).
\]
The extra boundary equality is what allows \(m=2t\), not just \(m\ge2t+1\).

**Why the bracket is positive.** Write \(k=n-r\). The hook formula gives
\[
f^{(k,\mu)}=\binom nr f^\mu C_k(\mu),\qquad
C_k(\mu)=\prod_{i\ge1}\frac{k+i-\mu_i}{k+i}.
\]
On adding one box in row \(i\) of \(\nu\vdash r-1\), the correction changes by the factor \((k+i-\nu_i-1)/(k+i-\nu_i)\), at least \((k-r+1)/(k-r+2)\). Under Plancherel growth the two marginals have weights \((f^\lambda)^2/|\lambda|!\). Averaging the squared edge bound therefore yields, for \(r\ge1,\ n\ge2r+2\),
\[
\frac{P_{n,k}}{P_{n-1,k}}
\ge\frac{n^2}{r}\left(\frac{k-r+1}{k-r+2}\right)^2
\ge\frac{9n^2}{16r}>n.
\]
Consequently \(B=2F_n-(n+m-1)yF_{n-1}\) has strictly positive coefficients through degree \(t-1\) when \(m\ge2t\): its constant is \(2\), and at positive degree \(r\le t-1\) the bound applies since \(n\ge2r+2\).

Finally, for \(E_{m,n}=F_{m-1}F_{n+1}-F_mF_n\), the Laguerre recurrence gives
\[
E_{m,n}=(n-m+1)yF_{m-1}B+(m-1)^2y^2E_{m-1,n-1}.
\]
At degree \(t\ge1\) the first term is strictly positive by stability and the bracket bound. The second is absent for \(t=1\), and otherwise nonnegative by induction at deficit \(t-2\), starting with \([y^0]E=0\). All four \(F\)-rows on the left agree with their reversed \(P\)-rows through degree \(t\), so this certifies the **original coefficient**, not just the auxiliary recurrence.
