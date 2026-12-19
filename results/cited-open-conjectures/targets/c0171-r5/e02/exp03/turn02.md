REPORT:
**No counterexample: every ring in the proposed family has \(R>\mathrm{rad}\).** Adding all the leaves can cost less than one unit of \(R\), but it does not increase the radius at all.

Let \(L=4k\), \(k\ge1\). At each position \(i\bmod L\), attach one leaf to hub \(H_i\), and join each of \(s\ge1\) pages at \(i\) to \(H_{i-1},H_i,H_{i+1}\). There are \(3sL\) edges of degree product \(3(3s+1)\) and \(L\) of product \(3s+1\). Thus \(\Delta=3s+1\), the cycle rank is \((2s-1)L+1\), and
\[
R=\frac{L(\sqrt3\,s+1)}{\sqrt{3s+1}}>L\sqrt{s}=R_{\rm core}.
\]
The strict inequality follows by squaring: \((\sqrt3\,s+1)^2-s(3s+1)=(2\sqrt3-1)s+1>0\).

**Radius certificate.** A hub and an opposite page are \(2k\) positions apart. Each edge changes position by at most one, and every hub-to-page path has odd length, so their distance is at least \(2k+1\). This gives a witness for every hub and page; each leaf is one step farther from its hub’s witness. Conversely, a hub can advance one or two positions in two edges, so it reaches every hub within \(2k\) steps and every page or leaf within \(2k+1\). Hence the radius, with or without leaves, is \(2k+1\). In particular,
\[
R>L\sqrt{s}\ge L>L/2+1=\mathrm{rad}.
\]

Exact edge sums and shortest paths confirmed this for all 24 pairs \(L\in\{4,8,12,16,24,32\}\), \(a\in\{1/16,1/6,1/5,1\}\), with \(s=\lceil aL^2\rceil\). For example, \(L=4,s=16\) has radius \(3\) and stripping cost \((64\sqrt3-108)/7<1\). In general the cost tends to \((1/\sqrt3-1/6)/\sqrt a\), while \(R-\mathrm{rad}\sim\sqrt a\,L^2\). The cheap-leaf prediction holds, but this family is ruled out for every parameter; the general conjecture remains unresolved.
