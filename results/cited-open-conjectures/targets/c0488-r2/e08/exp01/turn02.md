REPORT:

**The multiplication bound is sharp: every basepoint-free ten-space \(V\) of cubics in four variables satisfies \(\dim S_1V\ge27\).** With the supplied linkage reduction, this proves \(u_{10}(3,4)=H'_7(3,4)=39\). There is no counterexample in this case.

For the **split-cubic case**, the exact ternary quadratic shadow minima are \(b=(0,2,4,5,6,7,7)\). Using the trace bounds from the research log, the three successive traces in degrees \(3,2,1\) have dimensions \(a,c,e\) summing to 10. The computed upper bound for the quotient’s degree-four dimension is
\[
\max_{a+c+e=10}\left[
\max\{j:b_j\le a\}+\min(a,7-b_{6-c})+\min\!\left(c,\tbinom{e+1}{2}\right)
\right]=8,
\]
over \(0\le a\le7,\ 0\le c\le6,\ 0\le e\le3\). Thus \(\dim S_1V\ge35-8=27\).

For the **nonsplit case**, suppose \(\dim S_1V\le26\). A zero of the determinant of \(L:S_2\to S_3/V\) gives \(U=(V:L)_2\ne0\). Its dimension \(k\) is at most three because \(\mathbb P(U)\) avoids the codimension-three split-quadric locus. For \(\delta=\dim(S/(L,V))_4\), ternary socle pairing gives \(b_\delta\le k\), so \(\delta\le1\), and \(\delta=0\) if \(k=1\). Reduction modulo \(L\) then gives
\[
26\ \ge\ 15-\delta+\dim(V+S_1U).
\]
If \(U=\langle Q\rangle\), this forces \(\dim(V:Q)_1\ge3\). On a projective plane of such \(L'\), the induced \(10\)-by-\(9\) matrix \(L':S_2/\langle Q\rangle\to S_3/V\) drops rank somewhere: either a nonzero parameter gives the zero matrix, or the matrix plane meets the codimension-two rank-deficient locus. Hence one can choose \(L\) with \(k\ge2\).

Take independent \(Q_1,Q_2\in U\). They are irreducible and coprime. For \(J=(Q_1,Q_2)\) and \(N=V\cap J_3\), we have \(s=\dim N\ge10+8-12=6\). The exact lower-bound calculation is:

| \(s\) | \(\dim S_1N\) at least | Regular cubic multiples modulo \(J\) | Remaining contribution at least | Total at least |
|---:|---:|---:|---:|---:|
| 6 | 16 | 8 | 3 | 27 |
| 7 | 18 | 8 | 2 | 28 |
| 8 | 19 | 8 | 0 | 27 |

For the first column of bounds, lift \(N\) to \(S_1\oplus S_1\). If its projection has dimension \(a\), the kernel has dimension \(s-a\). Their quadratic shadows give at least \(f(a)+f(s-a)-1\), where \(f(a)=10-\binom{5-a}{2}\); the subtraction allows the unique quartic Koszul relation. For the last contribution, quotient by two regular cubics from \(V\bmod J\), leaving a \((2,2,3,3)\) intersection \(D\) and a cubic space \(E\) of dimension \(8-s\). Socle-six pairing gives \(h(2)=\dim D_1E\) and \(h(3)=\dim E\) in \(D/\operatorname{ann}(E)\). Its defining ideal contains a regular sequence of cubics, so Corollary 2.12 forces \(h(3)<h(2)\) when \(0<h(2)\le2\). This gives \(3,2,0\) as listed. **Every row contradicts 26.**

Independently, of all \(\binom{16}{6}=8008\) monomial basepoint-free ten-spaces, exactly **54** attained rank 27. One consists of the four pure cubes together with
\[
x_1^2x_2,\quad x_1^2x_3,\quad x_1^2x_4,\quad
x_1x_2^2,\quad x_1x_2x_3,\quad x_1x_2x_4.
\]

For the point-count conclusion, subtracting the 16 independent multiples of four regular cubics gives the six-space bound \(27-16=11\). The two remaining 40-point linkage profiles in the research log require that dimension to be at most 10 and 9, respectively. Neither survives.

Finally, the seventh tuple in the paper’s ordering is \((1,1,1,0,0)\), giving \(27+9+3=39\). For explicit attainment in any characteristic, choose \(c\notin\{0,1\}\), put \(P(t)=t(t-x_0)(t-cx_0)\), and take the ten-dimensional space
\[
x_1(x_1-x_0)S(4)_1+
\langle P(x_2),P(x_3),P(x_4),\,x_1x_2(x_2-x_0),\,x_1x_2x_3\rangle .
\]
There are no points at infinity. On \(x_0=1\), the slice \(x_1=0\) contributes 27 points; the slice \(x_1=1\) contributes 9 with \(x_2=0\) and 3 with \(x_2=1,\ x_3=0\). The total is exactly **39 distinct points**.
