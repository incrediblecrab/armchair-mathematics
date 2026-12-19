REPORT:

**No counterexample exists in the proposed family.** The exact minimum over all eligible cores and all ear lengths is
\[
\min(R-\mathrm{rad})=-2+\frac{\sqrt3}{3}+\frac{\sqrt2}{2}+\frac{2\sqrt6}{3}
\approx 0.917450.
\]
At this minimum the graph radius **equals** the distinguished cycle radius.

**Certificate.** On vertices \(0,\ldots,7\), take the core edges
\[
05,\ 06,\ 07,\ 13,\ 14,\ 15,\ 16,\ 23,\ 24,\ 56,
\]
where \(ij\) denotes the edge \(\{i,j\}\). The core contains the disjoint cycles \(0,5,6,0\) and \(1,3,2,4,1\). Its terminals \(a=2,b=7\) have degrees \(2,1\) and are distance \(s=5\) apart. Add the ear \(2,8,9,7\), of length \(L=3\). All ten eccentricities are \(4=\lfloor(L+s)/2\rfloor\). The edge-degree pairs \((2,2),(2,3),(2,4),(3,3),(3,4)\) have counts \(2,4,2,3,2\), respectively, giving the displayed gap directly.

The exhaustive search covered **9,593** eligible cores up to isomorphism, **199,445** unequal-degree terminal pairs, and **3,177,088** cases with \(2\le L\le 2h+1\). All-source BFS found **108,788** cases where the radius exceeded the cycle radius, by as much as two. Even among those cases, the smallest gap was strictly positive:
\[
-\frac{13}{6}+\frac{\sqrt2}{4}+\frac1{\sqrt6}
+\frac2{\sqrt{10}}+\frac3{\sqrt{15}}+\frac2{\sqrt3}
\approx 1.156888.
\]

For \(L\ge 2h\), the cycle retraction gives the radius lower bound \(\lfloor(L+s)/2\rfloor\), and terminal \(a\) attains it: every core vertex is within \(h-1\) steps and every ear vertex is within the cycle radius. Increasing \(L\) by two then adds one to both \(R\) and \(\mathrm{rad}\). Thus neither parity can yield a smaller gap later. This rules out the hypothesis for cores of orders \(6\)–\(8\), not the possibility of a counterexample elsewhere.
