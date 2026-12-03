REPORT:

No counterexample: at rank \(n=2\), the admissible-array series \(F\) and the proposed product \(P\) give exactly the same maximal boundary ratio for every level \(t\ge0\). With \(h=t+2\),
\[
\lim_{q\uparrow1}\frac{F_{0,t,0}(q)}{F_{t,0,0}(q)}
=\lim_{q\uparrow1}\frac{P_{0,t,0}(q)}{P_{t,0,0}(q)}
=\frac{1}{2\sin^2(\pi/(2h))}
=\frac{2h^2}{\pi^2}+\frac16+O(h^{-2}).
\]
The computation checked all 592,605 transition entries for \(0\le t\le24\) against the path definition. At each level, both ratio identities had zero residual modulo the cyclotomic polynomial \(\Phi_{4h}\). At \(t=2\), for example, the common ratio is \(2+\sqrt2\).

**Array certificate.** Between adjacent even-frequency columns \((a,c)\) and \((u,v)\), the four paths allow exactly the odd frequencies \(w\ge0\) satisfying \(w+\max(a,u)+\max(c,v)\le t\). Their count is the size of the intersection of the integer intervals \([a,t-c]\) and \([u,t-v]\). Thus the limiting transfer matrix is \(T=HH^\mathsf T\), where \(H\) records interval membership. Its Gram matrix satisfies
\[
(H^\mathsf TH)_{ij}=(\min(i,j)+1)(t+1-\max(i,j)),\qquad (H^\mathsf TH)L=hI,
\]
where \(L\) has diagonal \(2\) and adjacent diagonals \(-1\). Hence \(T\) has positive Perron vector \(Hs\), with \(s_i=\sin((i+1)\pi/h)\). This vector gives the actual \(q\uparrow1\) boundary ratio: a fixed prefix of \(m\) weighted transfers tends to \(T^m\), and its minimum and maximum column ratios bound the ratio for every positive tail. Since \(T^2>0\) via the full interval, both bounds converge to the Perron ratio as \(m\to\infty\).

The two profiles select the full interval and the endpoint singleton \(\{t\}\). These maximize and minimize the interval sum of \(s_i\), respectively. Their ratio is \(\sum_{j=1}^{h-1}\sin(j\pi/h)/\sin(\pi/h)=1/(2\sin^2(\pi/(2h)))\).

**Product certificate.** The theta exponent pairs are \((h-1,h)\) and \((1,2)\), both at modulus \(2h\). Setting \(x=\pi/(2h)\), the theta sine limit gives \(\sin((h-1)x)\sin(hx)/(\sin x\sin(2x))=\cos x/(\sin x\sin(2x))=1/(2\sin^2 x)\).

The quadratic boundary contrast is real, but the product reproduces it exactly. This test therefore cannot refute the explicit identity or Primc’s weaker periodicity conjecture; it does not prove either.
