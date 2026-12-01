REPORT:

**F9 is ruled out for the entire family.** For every integer \(s,t\ge2\) and \(A,B\ge4\), the dual Chow polynomial of the proposed rank-seven 2-sum has **six distinct negative real zeros**. This supports Conjecture 7.3 for these matroids, not for matroids in general.

Write \(H^*(x)=(1+x)^6G(x/(1+x)^2)\). Exact flag enumeration at \(s=2,t=3\) gave the following coefficients of \(G(z)\), in ascending order:
\[
\begin{aligned}
g_0&=48AB+32A-3,\\
g_1&=2796AB+2027A+132B+156,\\
g_2&=11590AB+8950A+1074B+1829,\\
g_3&=3156AB+2564A+422B+823.
\end{aligned}
\]
On \(A=B=N\), the cubic discriminant has degree eight, leading coefficient \(563015359583808\), and all nine coefficients are positive. At \(A=B=4\), the ascending coefficients of \(H^*\) are \((893,58886,454872,857021,454872,58886,893)\).

**Uniform root certificate.** I grouped flags by tip status and the number of occupied spokes on each side, obtaining 2,064 flag types including the empty flag. Before reaching its local top, each side names at most three spokes and can choose a singleton on the long spoke only once. Counting those choices gives an expansion of \(G\) in the 49 basis terms
\[
\binom{s-2}{i}(A-4)^a\binom{t-2}{j}(B-4)^b,
\qquad a,b\in\{0,1\},\quad i+a\le3,\quad j+b\le3.
\]
Every basis term is nonnegative on the parameter domain, and the constant term of the basis is \(1\). At each endpoint \(z=-p/q\) below, the table gives the exact extremum over the 49 coefficients of \(q^3G(-p/q)\) needed to certify its sign.

| Interval for \(z\) | Left endpoint: all coefficients | Right endpoint: all coefficients |
|---|---:|---:|
| \((-4,-3)\) | \(\le -7216\) | \(\ge 3292\) |
| \((-1/4,-1/5)\) | \(\ge 176\) | \(\le -2816\) |
| \((-1/48,-1/64)\) | \(\le -156112\) | \(\ge 577331\) |

Thus the same three disjoint intervals isolate the three zeros of \(G\) for **every** parameter choice. Each such zero \(z<0\) yields two roots of \(H^*\) satisfying \(x+x^{-1}=1/z-2<-2\); they are distinct, negative, and reciprocal.
