REPORT:

**No counterexample exists in this family.** For primes \(p\equiv7\pmod8\), the coset graph of the even-like binary quadratic-residue code is distance-regular exactly at \(p=7,23\). The unique maximizing distance is \(d\) at \(p=7\) and \(d-1\) at \(p=23\). This closes the branch, not the general conjecture.

To rebuild the graphs, index coordinates by \(\mathbb F_p\). Let \(Q\) be the binary span of the translates of the indicator of the nonzero squares, and let \(C\) be its even subcode. The vertices are cosets modulo \(C\); the steps are the coordinate unit vectors. Breadth-first enumeration gives the following backward counts. In both graphs \(a_i=0\), so \(b_i=p-c_i\). Recurrence (7) then gives the exact scores in (2):

| \(p\) | \(d\) | \(\theta_1\) | \(c_1,\ldots,c_d\) | Eligible \(R_i\), in increasing distance order | Maximizer |
|---:|---:|---:|---|---|---:|
| 7 | 3 | 1 | \(1,6,7\) | \(3,\ 27/7\) | \(i=3\) |
| 23 | 7 | 9 | \(1,2,3,20,21,22,23\) | \(77/8,\ 1925/141,\ 63/4,\ 343/23\) | \(i=6\) |

**Why no larger prime can work.** Let \(s\) be the minimum nonzero weight of \(Q=C^\perp\). The unit steps are distinct: a weight-two word in \(C\) would have cyclic shifts spanning the entire even subspace. Thus a character indexed by \(w\in Q\) has eigenvalue \(p-2\operatorname{wt}(w)\), and the \(\theta_1\)-characters are precisely the weight-\(s\) words. At the all-ones coset they all have sign \((-1)^s\). If \(s\) is even, its standard image equals that of zero, contradicting injectivity under distance-regularity.

If \(s\) is odd, the all-ones coset consists of the odd words of \(Q\), so its distance from zero is \(s\) and \(u_s=-1\). Strict cosine decrease forces \(d=s\); injectivity makes this the unique vertex at distance \(d\). Since \(b_i>0\) for \(i<d\), every geodesic from zero extends to that vertex. Folding by the all-ones coset therefore gives every coset modulo \(Q\) a representative of weight at most \(r-1\), where \(s=2r-1\). Balls of this radius are also disjoint by minimum distance. Hence \(Q\) must be perfect:
\[
V:=\sum_{j=0}^{r-1}\binom pj=2^{(p-1)/2}.
\]

The exact arithmetic exclusion needs no perfect-code classification. Perfection puts every \(r\)-set in a unique weight-\((2r-1)\) support. Fixing an \((r-1)\)-set, the supports through it partition the remaining \(p-r+1\) coordinates into \(r\)-sets. Thus \(p+1=mr\). For \(m\ge10\), the bound \(V\le9^{r-1}(10/9)^p\) gives
\[
\frac{V}{2^{(p-1)/2}}\le\frac15
\left(\frac{10^{10}}{2^5\,9^9}\right)^r<1.
\]
For \(m=2,\ldots,9\), use \(V\ge B_r/m\), where \(B_r=\binom{mr}{r}\). Exact integer comparison gives tail cutoffs \(r_0=(2,2,3,3,5,7,15,253)\), respectively: at each cutoff \(B_r/m>2^{(mr-2)/2}\) and \(B_{r+1}/B_r>2^{m/2}\). The latter ratio increases with \(r\), since it equals \(m\prod_{j=1}^{m-1}(mr+j)/((m-1)r+j)\). Below the cutoffs, exactly 24 pairs had prime \(p\equiv7\pmod8\). The only volume equalities were \((p,s,V)=(7,3,8)\) and \((23,7,2048)\).
