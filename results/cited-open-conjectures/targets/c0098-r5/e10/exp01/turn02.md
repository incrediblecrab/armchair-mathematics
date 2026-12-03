REPORT:

**No counterexample.** The additive charge \(m+a-s\) eliminates every surviving profile at \(p=37\) and \(p=41\), before any quotient positions or point heights need to be chosen.

| \(p\) | Ray bound | Raw profiles | Passing profiles | Unordered cap assignments |
|---:|---|---:|---:|---:|
| 37 | Previous | 262,971,117 | 639 | 842 |
| 37 | With additive charge | 262,971,117 | 0 | 0 |
| 41 | With additive charge | 1,688,041,711 | 0 | 0 |

The independent \(p=37\) control reproduced all 842 assignments: 788 had no unused budget, 51 had one unit, and 3 had two. Every assignment violated \(m+a-s\) on at least one ray. The slice bound can also be sharp: at both primes the \(3\times3\) grid has exactly the seven finite slopes \(\{0,\pm1,\pm2,\pm2^{-1}\}\), attaining \(n-r+1=9-3+1\).

**The supplied paper also implies the conjecture for every prime**, without extrapolating from the computation. In fact its Lemmas 7.2–7.3 give at least \(p+2\) directions. To see this, translate a nonplanar \(p\)-point set \(A\) so it contains zero. Let \(F=M_{A,r}\) be its first nonzero moment polynomial; Lemma 7.2 gives \(1\le r\le p-2\). Form \(G(X)=\prod_{[v]\in D}(v\cdot X)\), with one representative per determined direction. Whenever \(G(x)\ne0\) at a rational point, the \(p\) values \(a\cdot x\) are distinct, so \(F(x)=\sum_{t\in\mathbb F_p}t^r=0\). Thus \(FG\) is a nonzero polynomial vanishing on \(\mathrm{PG}(2,p)\).

Suppose \(|D|\le p+1\). By (7.17)–(7.18), \(FG=\det(X^{[p]},X,U)\) with \(U\) homogeneous of degree \(r+|D|-p-1\le r\) (a negative degree already gives a contradiction). For each \([v]\in D\), substitute \(X=sb+tc\) using an \(\mathbb F_p\)-basis \(b,c\) of \(v^\perp\). Since \(v\cdot X\) divides \(G\), the determinant vanishes identically after substitution. It equals
\[
(s^pt-st^p)\det(b,c,U(sb+tc)),
\]
so \(v\cdot X\mid v\cdot U\). This holds for every chord direction, exactly the hypothesis of Lemma 7.3. That lemma forces \(U=qX\), making the determinant zero identically, contrary to \(FG\ne0\). Hence \(|D|\ge p+2\), sharp for the \(p=3s+1\) family in the research log.
