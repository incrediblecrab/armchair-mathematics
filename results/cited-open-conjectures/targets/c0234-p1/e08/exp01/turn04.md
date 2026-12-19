REPORT:

**No counterexample. The curve construction gives \(g(D(29,q))=g(D(30,q))=34\) for every prime power \(q\ge4\).** At half-length \(n=17\), the proof covers \(q\ge2143\) uniformly in the characteristic; exact computations cover the smaller fields. More generally, the proposed limiting minors are nonzero in every characteristic for every odd \(n=2m+1\).

**Direct certificate from (1).** Over \(\mathbb F_{19}\), take the eight \((t,u)\) points
\[
(1,5),(5,13),(10,2),(16,17),(8,16),(7,14),(15,10),(14,9).
\]
Interpolation and peeling gave the half-word
\[
w=(4,16,15,15,14,8,6,8,6,3,8,13,18,17,9,2,9).
\]
Starting at the zero edge, use \(ww\) as alternating increments to \(l_0,r_0\), left first. After each increment, solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\). At **both** \(k=29\) and \(k=30\), all adjacency residuals were zero at every step, both final endpoints were the all-zero vectors, and there were exactly 17 distinct vertices in each part. Thus this is a 34-cycle, not just a word passing a polynomial test.

**Why the peel works generically.** Write \(P=Y^m-c\), and reverse the coefficient lists of \(A,P\) to form \(a(z)=z^mA(1/z)\), \(b(z)=z^mP(1/z)\). Let \(M_d\) consist of the first \(d\) coefficient columns, starting at degree zero, of the first \(d\) rows
\[
a,\ b,\ za,\ zb,\ z^2a,\ z^2b,\ldots .
\]
These minors test the actual peel: subtracting \(b(0)/a(0)\) times each shifted \(a\)-row from its matching \(b\)-row and expanding down the first column leaves the same matrix construction for \(((b-b(0)a/a(0))/z,a)\). Thus successive nonzero minors give successive nonzero pivots and exact one-degree drops. The initial numerator \(b(0)\) is 1.

Now put \(t_i=sx_i\) on the formal branch \(u_i\to0\). Here \(u_i=O(s^n)\) in every characteristic, since the derivative with respect to \(u\) at the origin is \(-1\). With \(Z=sY\), interpolation at the fixed nodes \(1/x_i\) gives \(s^m c(Z/s)=O(s^n)\). The rescaled pair therefore limits to \((\prod_i(1-x_iZ),Z^m)\); rescaling changes each minor only by a power of \(s\).

For minor \(d\), put \(h=\lfloor d/2\rfloor\), \(r=\lceil d/2\rceil\), \(L=m-h\). In the limit the \(h\) shifted \(b\)-rows select columns \(0,\ldots,h-1\). Up to sign, the remaining determinant is
\[
\det(e_{L+i-j}(x))_{0\le i,j<r},
\]
where \(e_j\) is elementary symmetric and is zero outside its index range. Set \(x_{L+1}=\cdots=x_m=0\). The matrix becomes upper triangular, with diagonal \(x_1\cdots x_L\). Hence the monomial \((x_1\cdots x_L)^r\) has coefficient **\(\pm1\)** in the original minor. No prime can annihilate it. For \(m=8\), the 17 specialized determinants, with the retained variables set to 1, were
\[
(1,1,-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,1,1).
\]

**Explicit field-size bound.** Clear the interpolation denominators with
\(H=\prod_i t_i\prod_{i<j}(t_i-t_j)\). On the smooth projective model of \(u(u-1)=t^n\), there is one point at infinity; \(t,u\) have pole orders \(2,n\), and the genus is at most \(m\). In characteristic two this is the odd-degree Artin–Schreier model. In odd characteristic dividing \(n\), removing the square factor from \(1+4t^n\) gives the same genus bound on the normalization.

In any one point variable, coefficients of \(A\) have pole order at most 2, and coefficients of \(HP\) at most \(n\). Indeed, the \(i\)-th summand of \(Hc\) is
\[
u_i\,\frac{H}{t_i\prod_{j\ne i}(t_i-t_j)}
       \prod_{j\ne i}(1-t_jY).
\]
Apart from \(u_i\) it is independent of \(t_i\), and it has degree at most \(m\) in each other \(t_j\). Consequently \(H\) times the product of all cleared minors is a nonzero function of pole degree in each point variable at most
\[
D=2m+\sum_{d=1}^{2m+1}
 \bigl(2\lceil d/2\rceil+n\lfloor d/2\rfloor\bigr)
 =2m+2(m+1)^2+n\,m(m+1).
\]
With \(N\) affine rational points on the normalization, at most \(D\) choices at each successive coordinate can make a still-nonzero function identically zero in the remaining coordinates. Thus at least \((N-D)^m\) ordered tuples are good when \(N>D\). Weil gives \(N\ge q-2m\sqrt q\), so **\(q-2m\sqrt q>D\)** suffices. For \(n=17\), \(D=1402\) and the first sufficient integer is **2143**. On a good tuple, interpolation gives \(A\mid1+YcP\), the peel is legal, and \(XP+Xc=X^{17}\) gives the repeated-half closure.

**Finite coverage below the cutoff.** For all 317 primes \(17\le p<2143\), the first eight admissible nonzero \(t\)'s in increasing order sufficed. Starting with the smaller \(u\) in each fiber and using a bit mask to select the larger one, the first legal mask was 0 for 300 primes, 1 for 15, and 3 for two. Every resulting word was checked directly with (1) at both \(k\)'s.

For \(q=4,5,7,8,9,11,13,16\), there are fewer than eight distinct admissible rational \(t\)'s. A single Frobenius orbit of eight points on the **same curve** supplied each repair: an irreducible degree-eight \(A\mid1+YcP\) makes the interpolant and word descend to the base field. For example, over \(\mathbb F_4\), encoding \(a+b\alpha\) as \(a+2b\) with \(\alpha^2+\alpha+1=0\), the verified half was `11333233331133212`. The remaining powers of 2 and 3 below 2143 were also checked directly; certificates in prime fields persist in their extensions.

The hypothesis therefore supports the conjecture at an entire half-length. Failure to find eight **rational** nodes in the small fields was a limitation of that parameter choice, not a girth obstruction.
