REPORT:

**No counterexample exists in the mirror-image two-auxiliary family.** For every \(k\ge1\), the unique minimizer of \(\Delta=R-\lambda_2-1\), up to swapping auxiliary labels, is \((a,b,\varepsilon)=(k,0,1)\): two \(K_{k+1}\) cliques joined by one edge. Its gap satisfies
\[
0<\Delta_{\rm bridge}<\frac1{k+2},
\qquad
\Delta_{\rm other}>\frac1{k+2}
\]
for every other connected choice. Thus the bridge approaches equality from above, but changing its neighborhoods never produces a violation. This settles the hypothesis, not the general conjecture.

**Exact certificate.** Put \(q=\min(s,2k-s)\), \(d=|a-b|\), and \(y=\lambda_2+1-k\ge0\), the last inequality by interlacing with \(2K_k\). For \(x>0\), eliminating the clique blocks of \(A-(k+x-1)I\) gives
\[
y>x\iff P(x)<0,\qquad
P(x)=x\big[(k+x)(k+x-1+\varepsilon)-q\big]-d^2.
\]
Also, summing over edges directly from the definition of \(R\) gives
\[
L:=k+1-R=\tfrac12\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2,
\qquad \Delta=1-y-L.
\]
For \(k\ge4\), set \(t=q/k\). Since \(d\le q\), we have \(P(t)\ge t(t-1)(-k^2+k+t)\ge0\), hence \(y\le q/k\). When \(q=0\), the same conclusion follows from \(P(x)>0\) for every \(x>0\).

- **\(s<k\).** With \(r=\sqrt{s/k}\), the auxiliary edges contribute at most \((1-r)^2\) to \(L\); the clique edges contribute exactly \(s(k-s)(1/\sqrt{k-1}-1/\sqrt{k})^2\). Using \(1-r^2-(1-r)^2\ge r^2(1-r^2)\) and \(s(k-s)\ge k-1\) gives
  \[
  \Delta>\frac{k-1}{k^2}-\frac1{4k(k-1)}\ge\frac1{k+2}.
  \]
  The last inequality has numerator \((k-4)(3k-2)\) over a positive denominator.
- **\(s=k+h>k\).** The clique-edge loss is at most \(h(k-h)/(4k^3)\). The auxiliary-edge loss is at most \((h+1)^2/(4k^2)\): each squared inverse-degree difference is at most \((h+1)^2/(4k^2D)\), and \(s\le D=s+\varepsilon\). Thus \(\Delta\ge G(h):=h/k-h(k-h)/(4k^3)-(h+1)^2/(4k^2)\). This quadratic is increasing on \([1,k]\), and \(G(1)-1/(k+2)=(3k^2-9k+2)/(4k^3(k+2))>0\).
- **\(s=k\), nonbridge.** Here \(d\le k-2\). At \(x=1-1/k\), changing \((q,d)\) from \((k-1,k-1)\) to \((k,k-2)\) increases \(P(x)\) by \(2k-4+1/k>0\). Hence \(y\le1-1/k\). All core degrees equal \(k\), so \(L\le(1-\sqrt{k/(k+1)})^2<1/(k+1)^2\). Consequently \(\Delta>1/k-1/(k+1)^2>1/(k+2)\).

**Bridge and finite checks.** For the bridge, the spectral polynomial gives \(v=1-y=2/(k+2+\sqrt{(k+2)^2-4})\), so the exact gap is
\[
\Delta_{\rm bridge}=v-(1-\sqrt{k/(k+1)})^2\sim \frac1{k+1}.
\]
Indeed \(1/(k+2)<v<1/(k+1)\) and \(v-1/(k+2)=v^2/(k+2)\). The squared loss lies strictly between \(1/[4(k+1)^2]\) and \(1/(k+1)^2\), proving the stated bridge bounds for \(k\ge2\).

For \(k=1,2,3\), integer-square-root bounds on the actual edge sums and rational root isolation of the adjacency characteristic polynomials certified all three bridge bounds and all 23 nonbridge gaps; the latter were all greater than \(414514930/10^9\). The profile computation also covered **723,776 connected splits** through \(k=128\). At \(k=2^{20}\), the bridge gap lay in \([953672270,953672271]/10^{15}\); adding one opposite neighbor and removing the auxiliary edge raised it to \([1907344540,1907344541]/10^{15}\).
