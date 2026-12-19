REPORT:

**The family \(n=15m^2+1,\ k=15m+1\) contains no counterexample.** The exact hook brackets certify strict log-concavity for every \(1\le m\le24\), and the estimates below extend the certificate to every \(m\ge5\). This rules out the proposed family, not a counterexample elsewhere.

At \(m=1\), the exact triple is \((225,1,0)\), so \(D=1\). For interior cases, write \(T=P_{n,k}^2/(P_{n,k-1}P_{n,k+1})\), \(r=n-k\), and \(L_j=\max(0,U_{n-j}-V_j)\). At \(m=2,3,4\), the exact floors of
\[
10^8\left(\frac{L_k^2}{U_{r+1}U_{r-1}}-1\right)
\]
are respectively \(11067589,\ 6211873,\ 4383695\). Even at the largest computed case, \((n,k)=(8641,361)\), the brackets give \(658217\le10^8(T-1)\le658218\). The observed \(\sqrt n\log T\) decreases from approximately \(0.819832081\) to \(0.609854672\), consistent with the predicted \(2/\sqrt{11}\approx0.603023\).

**Uniform certificate.** For \(m\ge5\), put \(h=k-1\ge75\) and \(M=n-1=h^2/15\). The key point is that the Charlier recurrence needs indices only through \(r+1=M-h+1\le M\). Thus the induction in Lemma 3.8 gives \(R_i\ge(n-i)/2\) and, for \(2\le i\le r+1\),
\[
1<R_{i-1}-R_i\le1+\frac2{h+1}+\frac{8M}{h^2}<2.
\]
Consequently \(t_i=i/R_i^2\le4/15\), with increments at most \(4/h^2+32M/h^3\). The convolution estimate for \(H_i=U_i/A_i\) then gives
\[
0\le H_{i+1}-H_i\le\frac{1664}{1815h}+\frac{208}{121h^2}<\frac1{h+1};
\]
the last inequality reduces to \(151h^2-4784h-3120>0\). Since \(R_{r+1}\le h\) and \(R_r-R_{r+1}>1\), the comparison in (3.18) yields \(U_r^2/(U_{r-1}U_{r+1})>k/(k-1)\).

For the hook error, \(\sum_{i=1}^r2i/(n-i)^2\le2M/h\), while \(15n=h^2+15<k^2\). The geometric-sum and factorial bounds of Lemma 3.8 therefore give
\[
\frac{V_k}{U_r}
\le \frac{4n^3}{k^2(k+1)^2}
 \left(\frac{e^2n}{(k+1)^2}\right)^{k+1}e^{60M/(13h)}
<\frac{32k^2}{50625}\left(\frac{104}{135}\right)^k
<\frac1{100k}.
\]
The last comparison holds by exact arithmetic at \(k=76\); after multiplying by \(100k\), its left side decreases by a factor at most \(5934929/7407720<1\) per step. Combining the central lower bound with the neighboring upper bounds certifies
\[
T-1>\left(1-\frac1{100k}\right)^2\frac{k}{k-1}-1
=\frac{9800k+1}{10000k(k-1)}>0.
\]
