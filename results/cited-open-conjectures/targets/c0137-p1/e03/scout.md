**I have no certified counterexample to Nicol’s conjecture.** Classical methods do give two exact exclusions: the proposed kernel for \((15,35)\) is irreducible over \(\mathbb Q\), and the trace search for \((680,257)\) cannot succeed in degrees \(1\) or \(2\). Neither result rules out an exceptional factorization of the original sum.

1. **Shared-prime kernels: odd compositions give splits; the lowest homogeneous term rules one out for \((15,35)\).** Write \(f=\Phi_a/\Phi_b\), so the kernel equation is \(f(Y)=-f(X)\). A classical construction to look for is \(f=h\circ u\), with \(h\) an odd rational function of degree greater than one: clearing denominators in \(u(Y)+u(X)\) gives a proper kernel factor. Odd powers and odd-degree Chebyshev polynomials are examples of outer functions \(h\).

   For the proposed seed, set \(A=\Phi_{15}\), \(B=\Phi_{35}\), of degrees \(8,24\). By reciprocity, reversing both variables gives the kernel
   \[
   L(u,v)=u^{16}A(u)B(v)+v^{16}A(v)B(u).
   \]
   Its lowest homogeneous term is \(u^{16}+v^{16}\), the homogenization of \(\Phi_{32}\), hence irreducible over \(\mathbb Q\). In any split \(L=FG\), one factor \(F\) must therefore have degree at least \(16\) in **each** variable, while \(G(0,0)\ne0\) and \(G\) has degree at most \(8\) in each. Now \(G(u,0)\mid u^{16}A(u)\). Any root \(\alpha\) of \(G(u,0)\) would be a simple root of \(A\), so \(F(\alpha,0)\ne0\). But
   \[
   L(\alpha,v)=v^{16}A(v)B(\alpha)
   \]
   vanishes to order \(16\) at zero, forcing \(G(\alpha,v)\) to do so despite its degree bound. Thus \(G(u,0)\) is constant, and so is \(G(0,v)\) by the same argument. The two axis restrictions of \(L\) then force \(F\) to have full degree \(24\) in both variables, making \(G\) constant. **The same exclusion works whenever the totient gap is a power of two larger than the smaller totient.** It does not decide the specialization \((555,1295)\).

2. **Dyadic repeated factors: characteristic-two square-free testing gives an extra exact sieve.** Rather than reduce the elimination polynomial \(H\) modulo \(2\), use the derivative directly. Write
   \[
   \overline{\Phi_m}=E(x)^2+xO(x)^2\quad\text{in }\mathbb F_2[x].
   \]
   Then \(\bar S=(x^{N/2}+1+E)^2+xO^2\) and \(\bar S'=O^2\). Thus a single unit gcd
   \[
   \gcd\!\left(O,\ x^{N/2}+1+E\right)=1
   \]
   excludes a repeated rational factor. This is conclusive because \(S\) is monic when the degrees differ, so a monic repeated factor cannot disappear on reduction. A nonunit gcd is only a survivor. One further exact restriction on survivors: if \(h^2\mid S\) for monic integral \(h\), then \(h(0)=\pm1\), since \(S(0)=2\).

3. **Equal-degree traces: Kronecker’s integer-value divisor search prunes before Hensel lifting.** Throughout the proposed family, \(d=2\varphi(s)\) is divisible by \(4\) and \(\Phi_{8s}(x)=\Phi_{2s}(x^4)\). Evaluating \(S=x^dT(x+1/x)\) at \(i,-1,1\), respectively, gives
   \[
   T(0)=2,\qquad T(-2)=2,\qquad T(2)=p+1.
   \]
   Any integral trace factor with leading coefficient \(2\) has a monic quotient, so its next coefficient is odd. A linear factor \(2t+c\) would therefore have \(c=\pm1\) from \(T(0)\), yet neither \(c-4\) divides \(2\). This excludes degree \(1\) for the **whole family**.

   For a quadratic \(H=2t^2+bt+c\) with both roots in \([-2,2]\), one has \(b\) odd, \(c\mid2\), and \(H(-2)=8-2b+c\in\{1,2\}\): it is positive by the root condition and divides \(T(-2)\). These constraints leave only \(H=2t^2+3t-1\). Since \(H(2)=13\), it requires \(13\mid p+1\), which fails for \(p=257\). For higher degrees, the same three divisor constraints can be imposed before integer-relation search; exact division and Sturm counting, not a short modular relation, are the certificates.
