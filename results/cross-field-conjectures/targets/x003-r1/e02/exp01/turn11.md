REPORT:

**The statement is true: the exact maximum of \(\lambda(\Lambda)\lambda(\Lambda^*)\) is \(3\).** The bounded feasibility problem has maximum common margin \(t=0\). Of 1,000 independent numerical starts, 900 came within \(10^{-8}\) of zero; the decisive result was an exact interval computation that excluded \(t>0\) over the entire domain.

**Global certificate.** After scaling the shortest Euclidean basis vector to length one, write a size-reduced KZ basis as
\[
B=R\begin{pmatrix}1&a&b\\0&r&rc\\0&0&s\end{pmatrix}.
\]
Column signs allow \(0\le a,c\le 1/2\), with \(|b|\le1/2\). The first primal column and last dual column give product at most \(3/s\), so only \(s<1\) needs checking. KZ reduction gives \(r^2+a^2\ge1\) and \(s^2\ge r^2(1-c^2)\); hence \(3/4\le s<1\) and \(\sqrt3/2\le r\le2/\sqrt3\). The computation retained all ambient orientations, reducing \(R\) only by signed coordinate symmetries.

The verifier used 13 labels per side, the nonzero elements of \(\{-1,0,1\}^3\) up to sign. A subset suffices for **exclusion** because each label gives an upper bound on its systole. Where individual length bounds did not suffice, the verifier certified convex combinations \(x,y\) of primal and dual witnesses. Each combination stayed in one orthant, so its norm was the average of its witnesses’ norms. Exact Gram inequalities certified that \(x,y\) were parallel with \(|x\cdot y|=1\). Consequently,
\[
\lambda(\Lambda)\lambda(\Lambda^*)\le\|x\|_1\|y\|_1
=\frac{\|x\|_1^2}{\|x\|_2^2}\le3.
\]

The turn-10 verifier covered **2,110 shape boxes × 2,712 orientation cubes = 5,722,320 root pairs**. Its unresolved counts fell from **380,164 → 2,684 → 116 → 0** under subdivision. It used outward-rounded integer bounds on quaternion polynomials, without the paper’s packing bound or the angular estimates of turn 9. Both computations exhausted the cover at the exact target \(3\), not \(3+\varepsilon\).

**Sharpness certificate.** Take the integer column basis \(A\) and its scaled dual \(C\):
\[
A=\begin{pmatrix}3&-2&1\\-2&1&3\\1&3&-2\end{pmatrix},
\qquad C=38A^{-T}=\begin{pmatrix}11&1&7\\1&7&11\\7&11&1\end{pmatrix}.
\]
The columns give witness lengths \(6\) for \(A\) and \(19\) for \(C\). Any competing label has infinity norm at most \(\lfloor6\cdot11/38\rfloor=1\) or \(\lfloor19\cdot3/38\rfloor=1\), respectively. On the 13 labels the exact minima are \(6\) and \(19\), attained by seven and three labels up to sign. Thus the product is \(6\cdot19/38=3\); \(B=A/6\) attains common margin zero.

For the code ratio, Proposition 1 gives \(k d_Zd_X/n\le3\). Equality uses the paper’s separately proved membrane distance: its \([[114,3,(6,19)]]\) code attains \(3\cdot6\cdot19/114=3\).
