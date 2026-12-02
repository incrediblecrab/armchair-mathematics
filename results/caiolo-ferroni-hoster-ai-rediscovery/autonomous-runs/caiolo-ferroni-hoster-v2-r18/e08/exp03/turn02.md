REPORT:

**No counterexample occurs in this family.** All 16 face choices over each of \(\mathbb F_2\) and \(\mathbb F_3\) give rank-ten matroids whose dual Chow polynomials have **nine distinct negative real zeros**. The characteristic changes the polynomial in every case, but never the root count. This exhausts the proposed test without settling Conjecture 7.3 in general.

**Exact Sturm certificate.** Write \(H^*(x)=(1+x)^9G(x/(1+x)^2)\). In all 32 cases, \(Q=G/\gcd(G,G')\) had degree four and endpoint variations \((V(-\infty),V(0^-))=(4,0)\). Applying Sturm directly to the square-free part of \(H^*\) gave degree nine and variations \((9,0)\). Neither polynomial vanished at zero. The same three rational cuts also certify every quartic: the signs of \(G\) at \(-2/3,-1/10,-1/150\) were respectively \(-,+,-\), with positive leading and constant coefficients.

**Exact polynomials.** Set \(5=\infty\). Start with \(T\cup(0\,1)T\cup\{012\}\), and label the optional faces \(A=014,\ B=035,\ C=135,\ D=234,\ E=245\). The table gives the coefficients of \(G_2\) in ascending order. For each row the ternary polynomial is specified exactly by
\[
G_3(t)=G_2(t)+m\bigl(1+1004t+40776t^2+230144t^3+176896t^4\bigr).
\]

| Added faces | \(G_2\) coefficient vector | \(m\) |
|---|---|---:|
| None | \((487,259409,7134044,29998046,18090784)\) | 2 |
| \(A\) | \((763,369623,9848138,40629967,24169078)\) | 2 |
| \(B,C,D,E\) singly | \((881,423826,11182451,45776465,27056268)\) | 2 |
| \(AB,AC,DE\) | \((1401,614734,15694981,62971614,36682051)\) | 2 |
| \(AD,AE,BC\) | \((1423,628229,16054006,64414661,37513658)\) | 2 |
| \(BD,BE,CD,CE\) | \((1637,720014,18236336,72581323,41962681)\) | 3 |

The integer computation used exact elimination on the oriented boundary matrix. Counting kernel vectors supported on each subset \(S\) gave \(p^{|S|-r(S)}\); single-element rank increments then identified the flats. On those flats I computed \(H^*=(W^{-1}A)_{\hat0\hat1}\), with \(W_{st}=(-1)^d(1+x+\cdots+x^d)\), \(A_{st}=(-x)^d\), and \(d=r(t)-r(s)\).

The field comparison isolates the effect of the triangulations: **\(m\) is exactly the number of subsets whose rank changes**. Each is a ten-face circuit-hyperplane of binary rank nine that becomes a ternary basis; every other subset keeps its rank. The single-triangulation controls gave \(U_{9,10}\) and \(U_{10,10}\), respectively, and the tetrahedron gave \(U_{3,4}\) over both fields. Even the four choices with a third rank change retain the same strict root separators.
