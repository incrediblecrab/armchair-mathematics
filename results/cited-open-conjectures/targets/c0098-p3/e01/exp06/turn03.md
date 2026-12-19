REPORT:

No counterexample exists if the supplied paper’s Lemmas 7.2–7.3 hold. In fact, they imply the stronger bound **\(|D|\ge p+2\)**. The exact slope-orbit search attained \(p+2\), but never \(p+1\) or less.

**Exact computation.** I counted each distinct orbit of normalized directions \((1,u,v)\) once and checked nonplanarity by a nonzero affine determinant.

| Graphs tested | Exact result |
|---|---|
| All 113,584 uniform pairs \(Q=(x^a,x^b)\), \(2\le a<b\le p-1\), primes \(5\le p\le151\) | Minimum \(p+2\) when \(3\mid p-1\). After excluding graphs supported on at most three lines through the origin, the minimum was \((3p+1)/2\) at **every** tested prime. |
| All 713 specified pairs \((p,k)\) with \(p\le1201\), \(6\le k\mid p-1\), \(3\mid k\) | Smallest excess \(|D|-p=12\), at \((p,k)=(7,6)\), with 19 directions. Thus the collinear base triples did not produce a near miss. |
| Cubic-coset switches, omitting the purely piecewise-linear case and testing uniform pairs separately | At \(p=7,13,19,31,37,43,61,67,73\), the respective switch minima were \(11,21,30,48,57,66,93,102,111\). |

For a reproducible nonlinear switch, take \(p=7\), \(H=\{1,6\}\), and \(Q(0)=0\). On \(3^iH\), set \(Q(x)=(c_i x^2,d_i x^2)\) with \(c=(1,0,6)\), \(d=(1,1,5)\). The determinant based at \(x=0\) with rows from \(x=1,2,3\) is \(4\bmod 7\). Direct pair enumeration gives exactly these 11 normalized slope pairs:
\[
(0,0),(0,3),(0,4),(1,1),(2,4),(2,5),(3,4),(4,3),(5,2),(5,3),(6,6).
\]

**Why the bound holds beyond the search.** Translate any nonplanar \(A\) to contain \(0\). Let \(F=M_{A,r}\) be its first nonzero moment polynomial; Lemma 7.2 gives \(1\le r\le p-2\). Choose one vector \(v\) per determined direction and put \(G(X)=\prod_v(v\cdot X)\). If \(G(u)\ne0\), the \(p\) values \(a\cdot u\) are distinct, so \(F(u)=\sum_{t\in\mathbb F_p}t^r=0\). Thus \(FG\) is a nonzero polynomial vanishing at every rational projective point.

By (7.17), \(FG=\det(X^{[p]},X,U)\) for a homogeneous vector \(U\) of degree \(e=r+|D|-p-1\ge0\). For each determined \(v\), restrict this identity to \(X=Ys+Zt\), where \(s,t\) are an \(\mathbb F_p\)-basis of \(v^\perp\). Since \(v\cdot X\) divides \(G\), the restriction is the polynomial identity
\[
0=(Y^pZ-YZ^p)\det(s,t,U(Ys+Zt)).
\]
The first factor is not the zero polynomial. Hence \(v\cdot U\) vanishes identically on \(v^\perp\), giving \(v\cdot X\mid v\cdot U\).

If \(|D|\le p+1\), then \(e\le r\). This is exactly the degree range of Lemma 7.3, which forces \(U=qX\). The determinant would then be identically zero, contradicting \(FG\ne0\). Thus the counterexample hypothesis is ruled out, not merely unsuccessful in the tested range.
