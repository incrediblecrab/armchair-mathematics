REPORT:
No counterexample. At \(s=17\), **no \((154,18,2)\) biplane admits a \(C_{77}\) action free on points and blocks**, even before signing. The four-block Gram equations admit 40,229 labeled profiles modulo 7 and 724,064 modulo 11 for the fixed block sizes, but none can lift to a binary support modulo 77.

Here is a short exact certificate. Denote the four circulant subsets by \(A,B,C,D\) in row order, of sizes \(11,7,7,11\). Write \(E_p(S)=\sum_j |S\cap(j+p\mathbb Z)|^2\). Projecting the zero-shift coefficient of the support Gram equation gives
\[
E_p(A)+E_p(B)=16+2(77/p).
\]
Thus \(E_{11}(B)\le 30-11=19\) and \(E_7(A)\le38-7=31\). On at most two residue classes, seven marks have energy at least \(3^2+4^2=25\), and eleven marks at least \(5^2+6^2=61\). So \(B\) occupies at least three classes modulo 11, and \(A\) at least three modulo 7.

Evaluate the four subset polynomials at a primitive 77th root \(\zeta\), forming a matrix \(M\). Then \(MM^*=16I\), so \(\operatorname{adj}(M)=\lambda M^*\), where \(\lambda=\det(M)/16\). At every prime above 2, \(B(\zeta)\) is nonzero: group its seven terms by residue modulo 11. One class is empty and another has size one or two. Their coefficients, sums of distinct seventh roots in \(\mathbb F_8\), are respectively zero and nonzero. Since \(\operatorname{ord}_{11}(8)=10\), a relation among the eleven powers of an eleventh root over \(\mathbb F_8\) requires all eleven coefficients to be equal. Thus \(-C=\lambda\overline B\) makes \(\lambda\) integral at every prime above 2; it is integral elsewhere by its denominator. All conjugates have modulus one, so by Kronecker’s theorem \(\lambda=\pm\zeta^t\).

The two signs now give the contradiction. For \(+\), the union counted with multiplicity of \(C\) and a shifted reflection of \(B\) vanishes at \(\zeta\); for \(-\), use \(D\) and a shifted reflection of \(A\). Let \(q\) be the common block size and \(p=77/q\). The sum polynomial is divisible by \(\Phi_{77}\), which reduces modulo \(q\) to \(\Phi_p^{\,q-1}\). Hence its multiplicities modulo \(p\) are all congruent modulo \(q\). They total \(2q\), so each is a multiple of \(q\): **at most two residue classes are occupied**. This contradicts the three-class lower bound for \(B\) in the positive case and for \(A\) in the negative case.

The proposed symmetry is therefore ruled out. This does not exclude order 17 without that symmetry or prove Payne’s conjecture.
