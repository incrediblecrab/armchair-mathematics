REPORT:

**No counterexample. The proposed three-mode family is excluded for every prime \(p\equiv15\pmod{16}\), \(p\ge79\), and every real \(\lambda,\mu\) with \(\lambda\mu\ne0\).** At least one of the six chord centers \(\pm1,\pm2,\pm4\) has a spatial slope of odd multiplicity. Question 1.1 remains unresolved outside this family.

The finite-field square test covered all \(1{,}253{,}292{,}804\) normalized polynomial instances at both center types for the 82 eligible primes through 4943. The result was identical at every prime: **no polynomial passed at the residue center**; at the nonresidue center only \(f(b)=b^2-b\) passed. Even that matching failed the characteristic-zero slope equations at all 82 primes.

**Uniform exclusion certificate.** Write \(\zeta=e^{2\pi i/p}\) and \(E_j(X)=X^j+X^{-j}\). For a chord with center \(h\) and radius \(r\), the doubled slope contribution of mode \(k\) is
\[
E_{kh}(\zeta)\sum_{j=0}^{k-1}\zeta^{(k-1-2j)r}.
\]
If all slope multiplicities were even, one could match equal slopes at each center. For each \(c=1,2,4\), sum the differences of the matched three-component slope vectors at centers \(c,-c\). Each resulting row annihilates \((1,\lambda,\mu)\), so their determinant in \(\mathbb Z[\zeta]\) must vanish.

Reducing modulo two removes the matching choices: each chord contributes once regardless of its partner. Put \(L=\sum_{\chi(t)=-1}X^t\), where \(\chi\) is the quadratic character modulo \(p\). The symmetric difference of the signed nonzero radius sets at \(1,-1\) has mask \(W=E_1L+1+X\) modulo \(X^p-1\): away from \(0,\pm1\), membership means \(1+t\) and \(1-t\) have the same character; the exceptional radii are \(\pm1\), not \(0\). The three reduced rows are \(V(X),V(X^2),V(X^4)\), where
\[
V=(E_2W,\ E_3W(X^2),\ E_4[W+W(X^3)]).
\]
The constant term in the mode-three radius sum cancels because the two centers have equal chord counts.

At exactly half the primitive \(p\)-th roots \(\alpha\) in characteristic two, \(L(\alpha)=0\): squaring fixes \(L(\alpha)\), since \(2\) is a residue, and inversion exchanges its values \(0,1\), since \(-1\) is a nonresidue. At those roots \(V\) simplifies to
\[
(E_2(1+X),\ E_3(1+X^2),\ E_4(X+X^{3\chi(3)})).
\]
Multiply this vector by \(X^a/(X+1)^4\), with \(a=3,7\) for \(\chi(3)=+1,-1\), respectively, obtaining polynomial entries \(U_1,U_2,U_3\). The multiplier is nonzero at every primitive root. The determinant of the successive Frobenius rows is the product of the seven nonempty subset sums of the \(U_j\). Exact multiplication, stripping powers of \(X\), gave nonzero polynomials of degrees **26 and 36**, respectively. Neither can vanish at all \((p-1)/2\ge39\) roots with \(L(\alpha)=0\). Thus some specialization \(\zeta\mapsto\alpha\) has nonzero determinant, contradicting the required zero determinant over the reals.

An odd slope group of size \(j\) gives \(m_S(u)=|S|-j\) for a normal perpendicular to that secant direction and no other. As a direct check from the paper’s definition, for \(\lambda=\mu=1\), \(\theta=2\pi/p\), and \(u=(0,-z_2,\sin(2\theta))\), exact cyclotomic dot-product comparison found **only vertices \(0\) and \(2\) collide** at every tested prime. In particular, \(p=79\) gives \(m_S(u)=39\) on 40 points.
