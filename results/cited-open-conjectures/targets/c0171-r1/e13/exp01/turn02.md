REPORT:

**No counterexample in either batch.** The exact minimum was
\[
\Delta_{\min}=\frac1{\sqrt3}+\frac5{\sqrt6}-\frac1{\sqrt2}-\frac32.
\]
It exceeds the counterexample threshold \(3/2-\sqrt2\) by
\[
\min(R-\mathrm{rad})=\frac1{\sqrt2}+\frac1{\sqrt3}+\frac5{\sqrt6}-3>0,
\]
since \(5/\sqrt6>2\) and \(1/\sqrt2+1/\sqrt3>1\).

**Smallest minimizing cap:** take the cycle \(a,b,x,c,a\), attach one leaf at \(a\), and root at \(x\). The leaf is at distance \(h=3\) from \(x\), so attach a four-edge handle at \(x\). Its tip is distance \(7\) from the leaf, while \(x\) has eccentricity \(4\); hence \(\mathrm{rad}=4\). The edge-degree counts are one \((1,2)\), one \((1,3)\), two \((2,2)\), and five \((2,3)\). Thus \(R=1+1/\sqrt2+1/\sqrt3+5/\sqrt6\); subtracting \(R(P_8)=5/2+\sqrt2\) gives the stated \(\Delta_{\min}\).

The search covered **77,076 rooted isomorphism classes** of connected cyclic caps through order \(8\), and **485,695 rooted subdivision presentations** from connected cyclic cores through order \(7\), including roots inside the replacement path. Comparisons used integer enclosures of the edge weights and exact radical comparisons for overlapping enclosures. The same minimum occurred at every cap order from \(5\) through \(8\) and every replacement length from \(2\) through \(8\).

For every tested cap, extending its handle by \(2t\) adds exactly \(t\) to \(R\) and to the radius: the tip-to-deepest-vertex distance becomes \(2h+1+2t\), and the vertex \(t\) steps along the handle has eccentricity \(h+1+t\). Thus even extensions cannot close the gap. This rules out the hypothesis in the tested families, not for arbitrary cyclic caps.
