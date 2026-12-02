REPORT:

**No counterexample occurs in the two specified size pairs.** All 4,781 gluing orbits have dual Chow polynomials with eight distinct negative real zeros. This rules out the hypothesis for this census, not for other rank-9 binary 3-sums or for matroids generally.

| \((|V(G)|,|V(J)|)\) | Eligible \(G,J\) | Marked triangle–bond pairs up to automorphisms | Gluings before symmetry reduction | Gluing orbits | Distinct \(H^*\) |
|---|---:|---:|---:|---:|---:|
| \((6,10)\) | \(16,9\) | 1,190 | 80,556 | 2,715 | 2,715 |
| \((5,12)\) | \(3,43\) | 1,176 | 71,568 | 2,066 | 2,063 |

**Exact certificate.** I computed \(H^*\) on the flats of each sum by solving \(AH^*=T\), with \(A_{st}=(-1)^j(1+x+\cdots+x^j)\) and \(T_{st}=(-x)^j\) for rank difference \(j\). In every orbit the square-free gamma polynomial had degree four and Sturm variations \((4,0)\) at \((-\infty,0)\). There is also a common certificate: every gamma quartic has signs \(+,-,+,-,+\) at
\[
-6,\quad -1,\quad -\tfrac14,\quad -\tfrac1{32},\quad 0.
\]
Thus each of the four intervening intervals contains exactly one root. Each such root \(z<0\) gives two distinct negative reciprocal roots of \(H^*\) via \(x^2+(2-1/z)x+1=0\).

**The bijection mattered, but never changed the root count.** For every fixed marked pair, inequivalent bijections gave distinct polynomials. I independently rebuilt nine representative gluings from their binary columns, enumerated their full flat lattices, and inverted the reduced sign-twisted reverse Möbius kernel directly. All nine matched the census and had direct square-free \(H^*\) Sturm variations \((8,0)\).

One reproducible example has binary columns, encoded as integers with the nine bits as coordinates,
\[
(4,8,5,11,16,27,22,32,64,96,33,128,192,256,384,258,354,323,387).
\]
Its lattice has 11,672 flats and \(\mu(\hat0,\hat1)=-1902\). Direct inversion gives the ascending \(H^*\) coefficients
\[
(1902,362417,6868652,33616167,55784271,33616167,6868652,362417,1902).
\]
