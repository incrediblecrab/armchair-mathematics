**The 32-dimensional join works for the finite-group alternative:** its equivariant \(H^*\) is polynomial and has an irreducible multiplicity of \(-1\) in degree \(3\). It does not answer the question for \(G=C_2\) or for ordinary \(h^*\). For the order-two search, equivariant Ehrhart reciprocity rules out the entire proposed \(4\times4\) graph family without enumeration.

**1. Permuted and reflected squares.** The relevant older reference is Alan Stapledon’s *Equivariant Ehrhart theory*; the following certificate follows directly from (1.1). Take the 44 vertices \((e_i,a e_i,b e_i)\), \(1\le i\le11\), \(a,b\in\{0,1\}\), in the affine lattice \(\sum u_i=1\). The polytope has dimension \(32\). Its degree-\(m\) cone slice is given by \(\sum u_i=m\) and \(0\le x_i,y_i\le u_i\). Assigning \(x_i\) and \(y_i\) ones independently among the same \(u_i\) slots decomposes every lattice point into \(m\) vertices, proving IDP.

Let \(K=C_3^2\) translate the first nine blocks and let two independent involutions reflect the \(x\)-coordinate in blocks 10 and 11. A permutation cycle of length \(\ell\) contributes
\[
(1-t^\ell)^3\sum_{s\ge0}(s+1)^2t^{\ell s}=1+t^\ell.
\]
A reflected block has identity value \(1+t\) and reflection value \((1+t^2)/(1+t)\): only even degrees \(2s\) contribute fixed points, with \(2s+1\) choices. Its sign multiplicity is therefore \(t/(1+t)\). The block contributions multiply because the homogenized cone is a product with additive degree.

The nine-block contribution is \((1+t)^9\) at the identity of \(K\) and \((1+t^3)^3\) elsewhere. Both cancel the two possible denominator factors \(1+t\), so every character value is polynomial. Averaging over \(K\), the multiplicity of the character trivial on \(K\) and nontrivial on both reflections is
\[
\frac{t^2\big((1+t)^9+8(1+t^3)^3\big)}{9(1+t)^2}
=t^2-t^3+O(t^4).
\]
This certifies noneffectiveness for \(C_3^2\times C_2^2\). The ordinary \(h^*\) is \((1+t)^{11}\), so its quotient does not have a negative coefficient.

**2. Bipartite edge polytopes.** Ohsugi and Hibi’s *Normal polytopes arising from finite graphs* is a reference for normality; integral bipartite flows also give IDP directly. The decisive tool here is Stapledon’s equivariant reciprocity. For a connected spanning \(4\times4\) graph, write \(H=H_P^*\), let \(V_1\) be the permutation representation on the lattice points of \(P\), and let \(I_m\) be the corresponding representation on the relative-interior lattice points of \(mP\). Since \(\dim P=6\), reciprocity gives
\[
t^7H(t^{-1})=\det(I-t\rho)\sum_{m\ge1} I_m t^m.
\]
Interior points have all margins positive. Thus \(I_m=0\) for \(m<4\), and \(I_4\) is either zero or trivial: the only possible point has every margin equal to one. If \(H\) is polynomial, it consequently has degree at most three, with coefficients
\[
H_0=1,\qquad H_1=V_1-\rho,\qquad H_2=I_5-\rho\otimes I_4,\qquad H_3=I_4.
\]
The homogenized vertices span \(\rho\), giving an equivariant surjection \(V_1\to\rho\); hence \(H_1\) is effective. If \(I_4=0\), then \(H_2=I_5\). Otherwise translation by the unique interior degree-four point embeds the degree-one lattice points equivariantly into the interior degree-five points, so \(I_5\) contains \(V_1\) and \(H_2\) is again effective. This excludes every connected graph in the proposed search.

**3. Cayley sums of boxes.** Two useful older techniques are the *chimney polytope* construction in Haase–Paffenholz–Piechnik–Santos, *Existence of unimodular triangulations—positive results*, and the Eulerian power-sum identities in Stanley’s *Enumerative Combinatorics*, vol. 1. The first applies because each box coordinate adds an interval with integral affine upper bound \((1-j)a_s+jb_s\) over height \(j\in[0,1]\); the slot argument already suffices for IDP.

The second gives a shortcut for the Diophantine search: compute the root condition **before** computing any quotient coefficients. With \(D_z=z\partial_z\), \(D_w=w\partial_w\), and \(d=\dim Q\),
\[
h_Q^*(-1)=2^{d+1}
\left.
\prod_s(1+a_sD_z+b_sD_w)\frac1{(1-z)(1-w)}
\right|_{z=w=-1}.
\]
Indeed, the operators multiply the coefficient of \(z^rw^j\) by the box count in height \(j\) and total degree \(r+j\). Evaluation at \((-1,-1)\) is regular. The tunable pair contributes just one operator \(1+XD_z+YD_w\), so this gives the exact affine equation in \(X,Y\); only its positive integer solutions need quotient testing. I do not know a verified pair yielding an ordinary counterexample.
