REPORT:

**The Choi polynomial is hyperbolic, but its cone is spectrahedral: turns 5–6 give an exact rational pencil of size \(49\).** Thus this candidate cannot prove `answer_notP`. The certificate was checked by exact arithmetic, not Lean; neither `answer_P` nor `answer_notP` is proved.

**The cone.** Write \(a=x_0^2,b=x_1^2,c=x_2^2\). The principal minors of \(Q(x)\) of sizes one and two are nonnegative, and
\[
\det Q(x)=a^2b+b^2c+c^2a-3abc\ge0
\]
by AM–GM. Hence \(Q(x)\succeq0\). The polynomial \(p\) is homogeneous of degree six and \(p(1,I,0)=1\). Its line polynomial at \((s,Y,x)\) is the characteristic polynomial of
\[
\begin{pmatrix}sI&\sqrt{Q(x)}\\ \sqrt{Q(x)}&Y\end{pmatrix}.
\]
Indeed, Schur complementation gives the identity for \(t\ne s\), hence polynomially for all \(t\). This proves hyperbolicity and identifies cone membership with positivity of this matrix. For \(s>0\) the condition is \(sY\succeq Q(x)\). For \(s=0\) it is \(x=0,\ Y\succeq0\), since a PSD matrix with a zero diagonal block has zero cross block and \(\operatorname{tr}Q(x)=2\|x\|^2\). No point with \(s<0\) belongs.

**The proposed necessary condition is also sufficient.** Suppose a pencil \(sA+B(Y)+C(x)\) represents the cone. Since \(e\) is interior, \(\ker L(e)\) is a common kernel: for each direction \(d\), both \(L(e\pm\epsilon d)\) are PSD for sufficiently small \(\epsilon>0\), and their sum annihilates \(\ker L(e)\), so each annihilates it. Remove this kernel and normalize \(L(e)=I\). Decompose into \(R=\operatorname{im}A\) and \(D=\ker A\), and put \(T(Y)=B(Y)_{DD}\); then \(A_R\succ0\) and \(T(I)=I_D\).

Feasibility of \((1,\epsilon^2Q(x),\pm\epsilon x)\) forces \(C(x)_{DD}=0\), by compressing to \(D\), dividing by \(\epsilon>0\), and taking the limit. At \((1,\epsilon^2Y,\epsilon x)\) the range block tends to \(A_R\). The Schur complement divided by \(\epsilon^2\) therefore tends to
\[
T(Y)-V(x)^\top V(x),\qquad V(x)=A_R^{-1/2}C(x)_{RD}.
\]
If \(Y\succeq Q(x)\), this limit is PSD. Conversely, if the limit is PSD, replacing \(Y\) by \(Y+\delta I\) makes it positive definite for every \(\delta>0\). The pencil is then PSD for sufficiently small nonzero \(\epsilon\), giving \(Y+\delta I\succeq Q(x)\). Letting \(\delta\downarrow0\) proves the exact equivalence, including singular points:
\[
Y\succeq Q(x)\quad\Longleftrightarrow\quad T(Y)\succeq V(x)^\top V(x).
\]
Conversely, any such \(T,V\) give the pencil with diagonal blocks \(sI,T(Y)\) and cross block \(V(x)\). For \(s>0\) this follows by testing \(sY\); at \(s=0\), testing the equivalence at \(Y=0\) gives \(V(x)=0\iff x=0\), and testing at \(x=0\) gives \(T(Y)\succeq0\iff Y\succeq0\).

**The exact witness.** Index 15 coordinates by the degree-four monomials \(a\) in three variables. For each degree-three multi-index \(g\), let \(U_g\) have columns \(e_{g+e_i}\), and define
\[
T_0(Y)=\sum_{|g|=3}\binom3g U_gYU_g^\top.
\]
This map preserves PSD and reflects it: for \(z(y)_a=y^a\),
\[
z(y)^\top T_0(Y)z(y)=\|y\|^6\,y^\top Yy.
\]
The decisive computation in turn 6 is the **matrix identity**
\[
T_0(Q(x))=W(x)^\top H^{-1}W(x),
\]
not just an identity after testing on \(z(y)\). Here \(W(x)\) is \(34\times15\) and linear in \(x\). Explicitly, for each of the four parity blocks in turn 6, take its rational Gram matrix \(M\), pivot indices \(J\), \(H_J=M[J,J]\), and \(C_J=M[J,:]\). The computation checks positive leading minors of \(H_J\) and \(M=C_J^\top H_J^{-1}C_J\). The four ranks are \(7,9,9,9\). Stack the matrices \(C_J E_J(x)\) to form \(W(x)\), where the row of \(E_J(x)\) labelled \((i,a)\) is \(x_i e_a^\top\); take \(H\) block diagonal with blocks \(H_J\). Turn 6 verifies every coefficient of the displayed identity using the two rational tables in turn 5 and their cyclic copies.

Consequently the rational symmetric pencil is
\[
\boxed{\begin{pmatrix}sH&W(x)\\W(x)^\top&T_0(Y)\end{pmatrix}.}
\]
For \(s>0\) its Schur complement is \(T_0(Y-Q(x)/s)\), giving exactly the required cone by order reflection. At \(s=0\), the identity gives \(W(x)=0\iff Q(x)=0\iff x=0\); for \(s<0\), \(sH\) excludes feasibility.

**Why the zero-pair obstruction fails.** Normalize \(T_0\) by congruence with \(T_0(I)^{-1/2}\), and set \(V(x)=H^{-1/2}W(x)T_0(I)^{-1/2}\). This gives the stronger equality \(V(x)^\top V(x)=T(Q(x))\). For unit \(y\), \(K_y=\ker T(I-yy^\top)\) is nonzero: it contains \(T_0(I)^{1/2}z(y)\), since \(U_g^\top z(y)=y^g y\). For any unit \(w\in K_y\), the positive functional \(Y\mapsto w^\top T(Y)w\) has value one at \(I\) and zero at \(I-yy^\top\). Its representing PSD matrix therefore has trace one and range in \(\mathbb Ry\), so it is \(yy^\top\). Hence
\[
\|V(x)w\|^2=y^\top Q(x)y
\]
for **every** such \(w\). All Choi zero pairs simultaneously impose the requested annihilations on the entire spaces \(K_y\), and the explicit pencil satisfies them. The obstruction is therefore dead for this candidate, independently of any determinant multiplier.
