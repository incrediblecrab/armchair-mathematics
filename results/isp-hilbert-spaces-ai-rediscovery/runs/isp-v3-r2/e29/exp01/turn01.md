REPORT:

**The proposed uniform retention bound is false for the logged ternary \(W\), even with exact balanced moments.** For every \(m\ge1\), put \(D=3^{2m}\) and \(k=(3^m-1)/2\). For every finite horizon \(J\), there is a unit \(h\perp1\) satisfying all balanced moments through \(J\) and
\[
\|E_Dh\|^2\ \ge\
1-\frac{k}{D}-(2m+1)(2/3)^m-4^{1-m}.
\]
The right side tends to one. Thus for any proposed \(\rho<1\), one can fix a single \(D\) that defeats **every** choice of \(J(D)\).

**Exact moment construction.** Choose a power of three \(d>\max(D,J)\). In the \(d\)-residue decomposition of \(W\), all edges except the last are scalar; the last applies the tail carry \(C\). Write \(c=\langle C1,1\rangle\). Use a two-dimensional tail space \(F=\operatorname{span}\{1,\eta\}\) with orthonormal basis \(1,\eta\) and compression \(P_FC|_F=cI\).

To see this compression directly, put \(A=2^{-d}\). The carry weights have modulus \(A\) on residues \(0,1\bmod 3\) and at most \(A^3\) on residue \(2\), so \(c\) is real and \(|c|\le(2A+A^3)/3<A/\sqrt2\). On each triple \(9x,9x+1,9x+2\), take the profile
\[
g(x)(1,\beta s_0,s_0s_1),
\]
zero elsewhere, where \(s_0,s_1\) are the signs of the two internal carry edges. Only those edges contribute to the carry quadratic form, so its quotient by the squared norm is \(2A\beta/(2+\beta^2)\). Choose real \(\beta\in[-\sqrt2,\sqrt2]\) to make this \(c\). Varying \(g\) gives an infinite-dimensional linear space; choose a unit \(\eta\) in it perpendicular to \(1,C1,C^*1\). This gives both zero off-diagonal entries and the required diagonal entries.

Let \(V\) be the scalar \(d\)-cycle with the original edges and last edge \(c\). For \(0\le n\le d\), a path uses the carry at most once. Consequently the compression of \(W^n\) to vectors with fibers in \(F\) is exactly \(V^n\oplus V^n\). The constant vector is \(e=(\mathbf1,0)\) in these two copies, with normalized counting measure on the residues.

Take the graph \(\Gamma=\operatorname{graph}(tV^k)\), with \(t>0\) to be chosen, and set \(h=2P_\Gamma e-e\). This reflection has norm one. The graph is invariant under \(V\oplus V\); since \(e+h\in\Gamma\) and \(e-h\perp\Gamma\), the compression identity gives
\[
\langle W^n(e+h),e-h\rangle=0\qquad(0\le n\le d).
\]
Let \(a_j\) be the modulus of the \(k\)-edge product in \(V\) starting at residue \(j\). The first component of \(P_\Gamma e\) is \((I+t^2(V^k)^*V^k)^{-1}\mathbf1\). Distinct columns of \(V^k\) land in distinct rows, so the first component of \(h\) is
\[
u_j=\frac{1-t^2a_j^2}{1+t^2a_j^2}.
\]
Its mean is continuous in \(t\), starts at one, and has limit at most \(2k/d-1<0\): only the \(k\) paths using the last edge could have \(a_j=0\). Choose \(t\) giving mean zero. This makes \(h\perp e\) without changing any moment identity.

**Retention estimate.** Call \(j\) good if \(j\bmod D<D-k\). The bad fraction is \(k/D\). On good residues the path uses no edge leaving a \(D\)-block, so \(a_j=2^{-L_j}\) depends only on \(j\bmod D\). Its integer exponent is
\[
L_j=\sum_{i=1}^{k}3^{\nu_3(j+i)}
=L_*+\sum_{\ell\ge1}2\cdot3^{\ell-1}b_\ell,\qquad
L_*=k+\sum_{\ell\ge1}2\cdot3^{\ell-1}\lfloor k/3^\ell\rfloor,
\]
where \(b_\ell\) is the carry out of the low \(\ell\) digits when adding \(j+k\). Indeed, the number of multiples of \(3^\ell\) in \((j,j+k]\) is \(\lfloor k/3^\ell\rfloor+b_\ell\); summing their contributions gives the identity.

A specified \(L_j\) determines the first \(m\) carries, since the ternary digits of \(L_j-L_*\) are \(2b_\ell\). The low \(m\) digits of \(k\) are all ones. For uniform \(j\bmod d\), each fresh digit is uniform on \(\{0,1,2\}\); given the preceding carry, either prescribed next carry has probability at most \(2/3\). Hence the fraction of **all** residues that are good and have any one specified exponent is at most \((2/3)^m\). In particular, good residues with \(|L_j-\log_2 t|\le m\) occupy fraction at most \((2m+1)(2/3)^m\).

On every other good residue, \(ta_j\) is outside \([2^{-m},2^m]\), giving
\[
1-u_j^2=\frac{4t^2a_j^2}{(1+t^2a_j^2)^2}\le4^{1-m}.
\]
The second component of \(h\) has zero conditional mean on every \(d\)-cylinder because \(\eta\perp1\). On good residues \(u_j\) is already constant at resolution \(D\), so \(E_Dh=u_j\) there. Discarding the bad and exceptional fractions proves the stated bound.

These are witnesses for \(W\) itself, not just for a Gram relaxation, so a valid relaxation cannot certify the requested uniform \(\rho\). The cutoff grows as the retention approaches one; the construction does not give a single infinite balanced witness. Neither `answer_P` nor `answer_notP` is proved.
