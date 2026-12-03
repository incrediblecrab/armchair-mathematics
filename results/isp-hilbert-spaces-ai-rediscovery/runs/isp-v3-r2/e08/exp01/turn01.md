REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an **exact finite-block correction** with squared cost at most \(2b_n+\varepsilon\), and a summable one-step estimate on the ternary operator when both vectors belong to the current residue space. There is a concrete obstruction to iterating that estimate: a low-cost correction must leave the *next* residue space. Without the residue-space hypothesis, the next residual dual norm can equal \(1\), even with all previous moments zero and two fixed orthogonal pins.

**1. Exact fresh correction.** Write \(E=\operatorname{span}\{I,T,\ldots,T^n\}\), let \(q:B(H)\to\mathcal Q(H)\) be the Calkin quotient, and set
\[
 f(A)=-\langle y,Ax\rangle,\qquad
 b=\sup_{\substack{A\in E\\\|qA\|\le1}}|f(A)|.
\]
If \(b<\infty\), then for any finite-dimensional forbidden spaces \(U,V\subset H\) and any \(\varepsilon>0\), there exist \(u\perp U,\ v\perp V\) with
\[
 \langle v,Au\rangle=f(A)\quad(A\in E),\qquad
 \|u\|^2+\|v\|^2\le 2b+\varepsilon .
\]
In particular, including \(E^*y\) in \(U\) and \(Ex\) in \(V\) makes every moment of \((x+u,y+v)\) through degree \(n\) exactly zero. Previous increments can be included in the forbidden spaces as well.

Here is the proof. If \(b=0\), take \(u=v=0\). Otherwise \(f\) vanishes on \(E\cap\ker q\), so Hahn–Banach extends it from \(qE\) to a functional \(F\) of norm \(b\) on \(\mathcal Q(H)\). On the self-adjoint part of the scalar-diagonal operator system in \(M_2(\mathcal Q(H))\), use the real functional
\[
 \begin{pmatrix}\lambda 1&a\\a^*&\mu 1\end{pmatrix}
 \longmapsto (\lambda+\mu)/2+\operatorname{Re}F(a)/b .
\]
It is positive: positivity of the matrix implies \(\lambda,\mu\ge0\) and \(\|a\|\le\sqrt{\lambda\mu}\). Its value on the identity is \(1\), so it has order-unit norm \(1\). Real Hahn–Banach extends it with norm \(1\) on the self-adjoint part; that extension is positive since \(0\le h\le1\) implies \(\|1-h\|\le1\). Complexify and pull back to \(B(H\oplus H)\). The resulting state \(\phi\) kills compacts and takes the value \(f(A)/(2b)\) on the upper-right matrix with entry \(A\in E\).

For clarity, the vector-state approximation needed here follows by finite-dimensional separation. For a finite self-adjoint test list \(B_i\), intersect, over finite-dimensional \(D\subset H\oplus H\), the closed sets of limiting tuples
\[
 K_D=\overline{\{(\langle z,B_i z\rangle)_i:\ z\perp D,\ \|z\|=1\}}.
\]
The intersection \(K\) is nonempty by compactness. It is convex: to approximate a convex combination of two points in \(K\) off \(D\), choose the first approximant \(z\) off \(D\), then the second \(w\) also off \(z\) and every \(B_i z\). The unit vector \(\sqrt t\,z+\sqrt{1-t}\,w\) gives the convex combination of the approximating tuples. For every real linear combination \(B=\sum a_iB_i\), the support value of \(K\) in direction \(a\) is
\[
 \inf_D\sup_{\|z\|=1,\ z\perp D}\langle z,Bz\rangle
\]
by compactness of the decreasing family. This bounds \(\phi(B)\) above, since compression off \(D\) does not change \(\phi(B)\) and the complementary projection has state value \(1\). Separation now puts \((\phi(B_i))_i\) in \(K\). Apply this to the real and imaginary parts of the upper-right tests for a basis of \(E\), off \(V\oplus U\). Multiplying both components of the approximating unit vector by \(\sqrt{2b}\) gives a fresh pair of total squared norm \(2b\) approximating \(f\) arbitrarily closely.

To get **exactness**, reserve finitely many pairs *before* taking that approximation. Put \(R=E\cap\{\text{finite-rank operators}\}\) and enlarge \(V\) by the ranges of a basis of \(R\). Fresh unit-pair evaluations \(A\mapsto\langle v,Au\rangle\) now span \((E/R)^*\), even after any further finite enlargement of the forbidden spaces. Indeed, if all those evaluations annihilate \(A\), then \(A(U^\perp)\subset V\), so \(A\) has finite rank. Select a basis of evaluations successively. After each selection \((u_i,v_i)\), forbid \(u_i,E^*v_i\) on the first leg and \(v_i,Eu_i\) on the second. This kills all cross terms without preventing the next independent selection.

Take the main approximating pair off all the reserved spaces. Its error functional belongs to \((E/R)^*\); its coefficients \(\gamma_i\) in the reserved basis can be made to satisfy \(\sum_i|\gamma_i|<\varepsilon/2\) by finite dimensionality. Add the reserved pairs with magnitudes \(\sqrt{|\gamma_i|}\) on both legs and the correcting phase on the first leg. The evaluations add exactly, while orthogonality makes the extra squared cost \(2\sum_i|\gamma_i|\). This also handles compact polynomial directions, where an arbitrarily small but nonzero error would not be small in the essential dual norm.

**2. A summable ternary estimate, with its precise hypothesis.** Let \(L_d\) be the functions of the residue modulo \(d=3^m\), \(m\ge1\). For the signed ternary operator \(W\) in the log, I get
\[
 \boxed{\quad x,y\in L_d,\quad \|x\|=\|y\|=1,\quad
 \langle y,W^r x\rangle=0\ (0\le r<d)
 \quad\Longrightarrow\quad
 b_{3d-1}(x,y)\le \frac{\sqrt{d-1}}3\,2^{-2d/3}.\quad}
\]

First, write
\[
 D_k=2^{-s(k)},\qquad
 s(k)=k+\sum_{\ell\ge1}2\cdot3^{\ell-1}\lfloor k/3^\ell\rfloor .
\]
Then \(\|W^k\|=D_k\): in a length-\(k\) window the number of multiples of \(3^\ell\) is at least \(\lfloor k/3^\ell\rfloor\), and the weight exponent \(3^{v_3(j)}\) equals \(1+\sum_{1\le\ell\le v_3(j)}2\cdot3^{\ell-1}\). Starting at residue zero modulo a power of three larger than \(k\) attains all the minima. In particular, for \(\deg p<3d\),
\[
 \left(\sum_{k<3d}|p_k|^2D_k^2\right)^{1/2}\le\|p(W)\|_{\rm ess}.
\]
Indeed, on the infinite-dimensional space supported on residue zero modulo \(3d\), the different powers land in disjoint residues and multiply norms by \(D_k\). Test on an orthonormal sequence there to remove any compact perturbation.

For \(k<3d\), the compression of \(W^k\) to \(L_{3d}\) equals the \(k\)-th power of the open weighted shift on those \(3d\) coordinates. A path crossing the last edge crosses it only once; its other weights are fixed, and that last weight has conditional mean zero by the two equally likely signs at each depth. All paths not crossing it are unchanged.

Write \(c_i=\prod_{j<i}w(j)\) for \(0\le i<d\), and \(h=c_{d-1}2^{-d}\). In the open shift there are three copies of the old block, connected by weights \(+2^{-d}\) and \(-2^{-d}\). On the copy index the signed shift is \(J e_0=e_1,\ J e_1=-e_2,\ J e_2=0\). An old vector uses the copy vector \(t=(1,1,1)/\sqrt3\), so
\[
 \eta_j=\langle t,J^jt\rangle,\qquad
 (\eta_0,\eta_1,\eta_2,\eta_3)=(1,0,-1/3,0).
\]
In normalized old residue coordinates \(X_i,Y_i\), define
\[
 U_r=\sum_{i<d-r}\overline{Y_{i+r}}X_i\,c_{i+r}/c_i,\qquad
 V_r=\sum_{d-r\le i<d}\overline{Y_{i+r-d}}X_i\,c_{i+r-d}/c_i .
\]
For \(0\le r<d\) and \(q=0,1,2\), tracing the path gives
\[
 \langle y,W^{qd+r}x\rangle
 = h^q\eta_q U_r+h^{q+1}\eta_{q+1}V_r .
\]
Indeed, the ending low coordinate is \(j=(i+r)\bmod d\); the low-coordinate factor is \(c_j/c_i\), and the number of copy transitions is \(q\) or \(q+1\) according as \(i+r<d\) or not.

The old zero moments say exactly \(U_r=0\). Hence the only possibly nonzero new moments are \(-h^2V_r/3\) at \(d+r\), \(1\le r<d\). Each wrap path contributing there crosses **two** multiples of \(d\), whereas \(\lfloor(d+r)/d\rfloor=1\). Its weight magnitude \(|h^2c_{i+r-d}/c_i|\) is thus at most \(D_{d+r}2^{-2d/3}\), by the extra count at \(\ell=m\) alone. Since \(\sum_i|X_iY_{(i+r)\bmod d}|\le1\), Cauchy–Schwarz over the \(d-1\) degrees and the essential coefficient bound prove the boxed estimate.

**3. Why that estimate does not iterate.** If the corrected pair were in \(L_{3d}\) and annihilated all degrees below \(3d\), its first vector would be supported after a cut and its second before the same cut. Indeed, for the open shift, a first nonzero coordinate at \(k\) gives iterates with successive first nonzero coordinates \(k,k+1,\ldots,3d-1\); these span the whole tail. The second vector must annihilate that tail. If either vector is zero, changing the corresponding old unit vector already costs \(1\).

But old unit vectors repeat in three blocks, each of squared mass \(1/3\). For any cut, at least two whole blocks lie on one side or the other without being split. On each such block either the old first vector or the old second vector must be erased. Consequently **any exact repair inside \(L_{3d}\) costs at least \(2/3\)**. Thus the summably cheap exact repair from parts 1–2 leaves \(L_{3d}\) for all sufficiently large \(m\), losing precisely the hypothesis needed at the next step.

Nor can one simply drop that hypothesis. Let \(f_0,f_1\) be the fixed normalized indicators of residues \(0,1\bmod 3\). In the coordinates modulo \(3d\), take \(x=\sqrt3 f_0\) restricted to the first \(d\)-block and \(y=\sqrt3 f_1\) restricted to the last \(d\)-block. These are unit vectors pinned at \(f_0,f_1\) by \(1/\sqrt3\). No power below \(d\) connects their supports. But \(W^{2d+1}x=-D_{2d+1}y\): each occupied coordinate crosses both connecting edges and takes one extra low step of weight \(+1/2\), for the same product \(-h^2/2\) as at starting coordinate zero. Testing with \(z^{2d+1}/D_{2d+1}\) gives \(b_{3d-1}\ge1\).

In fact \(b_{3d-1}=1\) here. Multiply both vectors by the same member of an orthonormal sequence of functions of the digits above modulus \(3d\). Every contributing path of length \(<3d\) from the first to the last block leaves those digits unchanged, so the pair evaluations are unchanged. The resulting first vectors are orthonormal and the second vectors are unit, giving \(|\langle y,p(W)x\rangle|\le\|p(W)\|_{\rm ess}\) by testing against compact perturbations. For this example any exact fresh repair with vanishing mixed terms costs at least \(2\), since cancellation at degree \(2d+1\) alone requires \(\|u\|\|v\|\ge1\).

This rules out a summable next-block bound based only on the previous zeros, unit norms, and fixed pins. The examples vary with \(m\); they do **not** rule out selecting a particular infinite trajectory of repairs with additional control of its higher-digit components. I did not establish such control or a Lean proof of either answer.
