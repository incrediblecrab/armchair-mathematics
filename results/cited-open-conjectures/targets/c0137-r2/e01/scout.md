I don’t know a counterexample to Nicol’s conjecture. One proposed starting point can be ruled out exactly: **\(x^4+x+1\) never divides \(\Phi_p+\Phi_{qr}\) for distinct odd primes \(p,q,r\)**, with no bound on their size. The methods below are classical; I’m not attributing these particular applications to an earlier paper.

**1. Equal totients: the seed \((241,1050)\) already has one guaranteed non-cyclotomic trace factor.** Let \(D_j(x+x^{-1})=x^j+x^{-j}\), the monic Chebyshev normalization. Since \(\Phi_{1050}(x)=\Phi_{210}(x^5)\), the seed’s trace polynomial is exactly
\[
H(Y)=1+\sum_{j=1}^{120}D_j(Y)+R_{210}(D_5(Y)).
\]
Its two highest coefficients are \(2,1\), so it is primitive. Exactly one of its primitive positive-leading irreducible factors has leading coefficient \(2\). That factor cannot be cyclotomic in trace coordinates, since every \(R_j\) is monic. **What remains to find is a monic factor having a conjugate outside the real interval \([-2,2]\)**, including a nonreal conjugate. This test is exact by Kronecker’s theorem: if all conjugates lie in the interval, the monic lift has all roots on the unit circle and hence is cyclotomic. I don’t have the second factor.

**2. Mirror pairs: use a finite-prime square test as well as Sturm’s test.** Writing \(\Phi_u(x)=E_u(x^2)+xO_u(x^2)\) gives the classical root-squaring identity
\[
E_u(Y)^2-YO_u(Y)^2=\Phi_u(Y)
\]
for odd \(u>1\), since \(\Phi_u(x)\Phi_u(-x)=\Phi_u(x^2)\). For an irreducible factor \(h\) of \(E_u\), Capelli’s composition criterion gives the proposed square test in \(\mathbb Q(\alpha)\). A cheap **exact rejection certificate** is an odd prime \(\ell\) and a simple root \(t\) of \(h\bmod\ell\) that is a quadratic nonresidue. Hensel lifting gives an embedding \(\mathbb Q(\alpha)\hookrightarrow\mathbb Q_\ell\) under which \(\alpha\) reduces to \(t\), so \(\alpha\) cannot be a square. The same sieve works for the trace lift in hypothesis 1: test \(t^2-4\) instead of \(t\), since the lifting equation is \(x^2-\alpha x+1=0\).

**3. Backward search: an exact root bound eliminates the first quartic.** Put \(h=x^4+x+1\). If a root \(z\) of \(h\) were a root of \(\Phi_p+\Phi_{qr}\), clearing denominators would give
\[
(1-z^p)(1-z^q)(1-z^r)=-(1-z^{qr})(1-z)^2.
\]
It suffices to contradict this at one conjugate: \(h\) is irreducible modulo \(2\) (no linear factor and not divisible by \(x^2+x+1\)).

Here is a rational enclosure certificate; all decimals are exact rationals. Take \(c=(-73+43i)/100\) and \(e=1/100\). Direct substitution gives \(|c|<0.85\), \(|h(c)|<0.008\), and \(|h'(c)|>2\). On \(|z-c|=e\),
\[
|h(z)-h'(c)(z-c)|
\le |h(c)|+6|c|^2e^2+4|c|e^3+e^4<0.009.
\]
Rouché’s theorem therefore places a root in the disk. There \(|z|<0.86\), \(|1-z|^2>3\), and \(|1-z^3|\le |1-c^3|+3(0.86)^2e<1.2\).

If \(3\) is among the three primes, the other two are at least \(5,7\); otherwise the three are at least \(5,7,11\), and \(1+0.86^{11}<1.2\). Thus the left side of the required identity has modulus at most \(1.2(1+0.86^5)(1+0.86^7)<2.5\). The right side has modulus greater than \(3(1-0.86^{15})>2.5\), since \(qr\ge15\). This excludes the quartic throughout the proposed search and beyond it, but does not decide the conjecture.
