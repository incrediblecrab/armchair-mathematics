**No counterexample is established.** There is an exact exclusion for the second hypothesis: the proposed seed \(U=x^4+x+1\) never divides \(\Phi_p+\Phi_{ab}\) for **any** three distinct odd primes \(p,a,b\). This removes one divisor from the search, not the whole family. I don’t know a pre-paper result that settles the conjecture. The following tests use classical polynomial factorization, Chebyshev polynomials, Sturm’s theorem, and Kronecker’s theorem.

**Unequal degrees: exclude the seed at one conjugate.** Put \(u=\sqrt{v+v^{-1}}\) and choose \(2/3<v<3/4\) with \(u(v^{-1}-v)=1\); the continuous left side is above \(1\) at the first endpoint and below \(1\) at the second. Then
\[
U=(x^2+ux+v)(x^2-ux+v^{-1}).
\]
A root \(\alpha\) of the first quadratic is nonreal, with \(\Re\alpha=-u/2\) and \(\rho=|\alpha|=\sqrt v<\sqrt3/2\). If the proposed divisibility held, clearing the cyclotomic denominators would give
\[
F=(1-\alpha^p)(1-\alpha^a)(1-\alpha^b)+(1-\alpha)^2(1-\alpha^{ab})=0.
\]
But \(F\) cannot be zero. The three primes in increasing order are at least \(3,5,7\), and \(ab\ge15\), so
\[
\left|F-\bigl[1+(1-\alpha)^2\bigr]\right|
\le (1+\rho^3)(1+\rho^5)(1+\rho^7)-1+4\rho^{15}
<\tfrac53(\tfrac32)^2-1+\tfrac48=\tfrac{13}4.
\]
Meanwhile \(\Re[1+(1-\alpha)^2]=2+u+(v^{-1}-v)/2>2+\sqrt2>13/4\). This is an exact nondivisibility certificate, independent of the index cutoff. For the other candidate divisors, two inexpensive exact screens before modular hashing are \(U(1)\mid p+1\) and \(U(-1)\mid2\).

**Equal totients: use a single real trace root to rule out a split.** Write \(L_j(x+x^{-1})=x^j+x^{-j}\), the classical Chebyshev normalization. For the proposed \(p=2q-1\) pairs, the trace polynomial is explicitly
\[
T(t)=\frac{L_p(t)+1}{t+1}
+\frac{L_q(t)^2-L_q(t)-1}{t^2-t-1}.
\]
Both quotients are polynomials. If an irreducible factor \(H\) of \(T\) has **even one** root \(\tau\in(-2,2)\), its lift \(x^{\deg H}H(x+x^{-1})\) is irreducible over \(\mathbb Q\): \(\tau^2-4<0\) cannot be a square in the real field \(\mathbb Q(\tau)\), so adjoining a root of \(x^2-\tau x+1\) doubles the degree. Thus a Sturm count can certify an individual lift without factoring it or locating all its roots. Cyclotomic lifts are identified by matching \(H\), up to a scalar, with the minimal polynomial of \(2\cos(2\pi/k)\); the index is then \(k\).

**Cubic fibers: turn each surviving \(h\) into a finite test for all primes \(r\).** At a genuine hit, \(y\) is the cube of a root of the monic sum, hence an algebraic integer. If its irreducible polynomial \(h\) is non-cyclotomic and \(y\ne0\), Kronecker gives a conjugate with \(|y|>1\); use that conjugate. With \(C(y)\ne0\), put
\[
M=(y^2+y+1)\bigl(B(y)^2/C(y)-A(y)\bigr).
\]
The required fiber equation and \(\Phi_{3r}(y)=(y^{2r}+y^r+1)/(y^2+y+1)\) imply
\[
|y|^{2r}\le |y|^r+|M-1|.
\]
Once \(r\) violates this inequality, every larger \(r\) does too. The comparison uses only real algebraic numbers, so it can be certified exactly. This gives an all-\(r\) stopping rule even when \(B^3-yC^3\) **does** have admissible factors; it does not assert that any of them yields a counterexample.
