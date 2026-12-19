**I know no counterexample. Two of the proposed searches can be ruled out exactly:** none of the blowups in hypothesis 2 can violate the conjecture, and neither can any graph with one of the three degree pairs in hypothesis 3. The unequal-port family in hypothesis 1 remains worth testing.

**1. Unequal ports: use rank-one gluing.** The relevant classical techniques are graph divisors (equitable quotients) and the bridge characteristic-polynomial formula; Cvetković, Doob and Sachs, *Spectra of Graphs* (1980), is a reference for this machinery. For lobe adjacency matrices \(A_i\) and port-indicator vectors \(u_i\), put
\[
f_i(z)=\det(zI-A_i),\qquad g_i(z)=u_i^\top\operatorname{adj}(zI-A_i)u_i.
\]
The cross block is \(u_1u_2^\top\), so the joined characteristic polynomial is exactly \(f_1f_2-g_1g_2\). This gives an independent check on the quotient polynomial even when the ports are unequal.

For the symmetric control \(k_1=k_2=k,\ a_i=1,\ r_i=k\), the antisymmetric quotient gives \(\lambda_2=(k-2+\sqrt{k^2+4k})/2\). Counting the three edge types gives the exact gap
\[
R-1-\lambda_2=
\frac{2}{k+2+\sqrt{k^2+4k}}
-\left(1-\sqrt{\frac{k}{k+1}}\right)^2>0.
\]
The first term exceeds \(1/(k+2)\); the subtracted term is less than \(1/(k+1)^2\). Thus a gap of order \(1/k\) is expected even without a violation.

**2. Eight-vertex cores: minimum degree rules out the whole search.** False-twin reduction is classical; see Kotlov and Lovász, *The rank and size of graphs* (1996). Here the decisive extra fact is that every proposed blowup still has minimum degree at least three. For degrees in \([\delta,\Delta]\), an edgewise comparison gives
\[
R\ge\frac{\sqrt{\delta\Delta}}{\delta+\Delta}
\sum_{uv\in E}\left(\frac1{d_u}+\frac1{d_v}\right)
=\frac{n\sqrt{\delta\Delta}}{\delta+\Delta}.
\]
Consequently, for \(n\ge11\),
\[
R\ge\frac{n\sqrt{3(n-1)}}{n+2}
\ge\frac{11\sqrt{30}}{13}>\frac92.
\]
But the stated rank-eight trace bound makes a violation require \(R<(5+\sqrt{15})/2<9/2\). This excludes **all** the proposed cores and multiplicities, not just the first 32 cores.

**3. Two degree classes: compress before rewiring.** The classical technique is variational interlacing; see Haemers, *Interlacing eigenvalues and graphs* (1995). The following exclusion is a direct calculation. Let \(x\) be the fraction of vertices of degree \(D\), \(g=D-d\), \(c=1+d+gx\), and \(P=I-J/n\). By min–max, \(\lambda_2+1\le\|P(A+I)P\|_F\), and expanding the squared norm gives
\[
U:=\|P(A+I)P\|_F^2=nc-c^2-2g^2x(1-x).
\]
For the three proposed pairs, \(R=n/2-h/(2dD)\). Since \(h\le n\min(Dx,d(1-x))\), putting \(b=\min(x/d,(1-x)/D)\) gives
\[
R^2-U\ \ge\ (c-n/2)^2+2g^2x(1-x)-n^2b/2.
\]
The right side is concave on each side of \(x=d/(d+D)\), so only that breakpoint and the endpoints need checking. At the endpoints it is a square. At the breakpoint, write \(H=d+D,\ p=dD\); completing the square in \(n\) gives nonnegativity whenever
\[
p g^2(H-2)-(H+2p)^2\ge0.
\]
For \((4,9),(9,16),(16,25)\), the left sides are respectively \(2675,\ 64319,\ 556319\). Hence \(R\ge\sqrt U\ge\lambda_2+1\) for all three pairs, regardless of the switch sequence or the order of the graph.
