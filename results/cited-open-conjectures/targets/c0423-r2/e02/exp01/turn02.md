REPORT:

**No counterexample can occur when \(20n+2\) has a prime-square divisor.** The \(p\)-neighbor hypothesis holds for every prime \(p\nmid10\), not just the 53 tested. This recovers Theorem 7.4 by the proposed route; it does not settle the squarefree case of Sun’s conjecture.

**Exact coverage computation.** Of the 31 projective lines in \(\mathbb F_5^3\), 6 are isotropic and 15 have nonzero square norm. Those 15 split into the signed-permutation orbits of \((0,0,1)\) and \((1,1,2)\), of sizes 3 and 12; write \(L,M\) for their orthogonal congruence lattices. For **each** norm residue \(2,3\bmod5\), exactly 8 vectors have perpendicular-line counts \((0,3)\) in the two orbits, and 12 have counts \((1,2)\). Thus every such vector is covered, including those with no perpendicular coordinate axis.

These are exactly the two genus classes. For any \(K\) in the genus of \(L\), the overlattice \(K+5K^\#\) replaces the norm-25 basis vector locally at 5 by one fifth of that vector and is unchanged elsewhere. It is integral unimodular of rank three, hence isometric to \(\mathbb Z^3\); \(K\) has index 5 in it. Its defining normal line cannot be isotropic, since that gives Gram rank one rather than two modulo 5. For a nonisotropic normal \(a\), the unimodular binary component at 5 has determinant square class \(Q(a)^{-1}\), so the local type matches \(L\) exactly for the 15 square-norm lines above. The two classes are distinct: \(r_L(1)=4\), \(r_M(1)=0\).

**Exact neighbor matrix.** With rows and columns ordered \(L,M\), for every \(p\nmid10\),
\[
A_p=\begin{pmatrix}p+1-4k&4k\\ k&p+1-k\end{pmatrix},
\qquad k=\frac{p+1-a(p)}5.
\]
Indeed, each row sums to \(p+1\), and reversing neighbor pairs gives the off-diagonal ratio \(4:1\) from the automorphism orders \(16,4\). By Eichler’s neighbor–Hecke relation the other eigenvalue acts on \(\psi=(\theta_L-\theta_M)/4\). The spinor-character obstruction is excluded **before** applying Deligne: at level 100 a unary theta constituent would require \(4r^2d\mid100\) with primitive odd character \(\eta\) of conductor \(r\), forcing \(r=5,d=1\). Its character at 11 would be \(\left(\frac{-4}{11}\right)\eta(11)=-1\), not \(1\). Thus the Shimura lift is cuspidal, and it is nonzero since \(b(1)=1\). Its weight-two eigenvalue \(a(p)\) satisfies \(|a(p)|\le2\sqrt p<p+1\), so **\(k>0\) for every eligible prime**.

Now write \(20n+2=p^2m\). Since \(m\equiv2\bmod4\), Legendre gives a three-square vector for \(m\); since \(m\equiv2,3\bmod5\), the coverage computation puts it in a copy of \(L\) or \(M\). In the first case scale by \(p\). In the second, take a \(p\)-neighbor \(N\) of \(L\) isometric to \(M\). Then \(pN\subset L\), because \(N/(N\cap L)\) has order \(p\). Either way \(L\) represents \(20n+2\), so Proposition 7.1 gives \(n=P(x,y,z)\).

**Numerical check at the known miss \(m=22\).** Direct enumeration gave a cross-edge at all 53 tested primes. At \(p=1009\) the matrix was \(\bigl(\begin{smallmatrix}206&804\\201&809\end{smallmatrix}\bigr)\). Although \(r_L(22)=0\), factoring every residual \(22\cdot1009^2-25w^2\) gave exactly \(4{,}824\) signed, ordered \(L\)-representations, agreeing with \(804\,r_M(22)=804\cdot6\). One explicit certificate is
\[
22\cdot1009^2=(-2049)^2+4266^2+25\cdot5^2,\qquad
P(-205,429,424)=1{,}119{,}889.
\]
