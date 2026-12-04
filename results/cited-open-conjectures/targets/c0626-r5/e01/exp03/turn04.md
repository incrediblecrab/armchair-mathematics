REPORT:

**The binary-core hypothesis is ruled out.** For every \(h\) and every \(q=2^a\ge4\), the maximum core length that can avoid \((\mathrm{XOR},\mathrm{weight})=(0,q)\) is exactly \(2(h+q)-2\), one term short of a counterexample. This holds for unrestricted masks, not just masks supported on three consecutive coordinates. It does not settle the conjecture for other constructions.

The exact indexed counts confirm the cutoff. At \((q,h,k)=(4,2,3)\), the proposed seed had \(N_{12}=0\), but all 16 possible one-term extensions had \(70\le N_{12}\le966\). At \((8,3,3)\), the seed had \(N_{24}=0\), but all 64 extensions had \(12{,}870\le N_{24}\le34{,}998{,}054\).

**An exact parity certificate explains why every full core fails.** Let \(L=2(h+q)-1\), \(d=2q-2\), and let \(E\subseteq\mathbb F_2^L\) consist of even selections with XOR zero. Its codimension is at most \(h+1\). The dot product on \(E\) is alternating, and its radical lies in \(E^\perp\), so its rank is at least \(L-2(h+1)=2q-3\). Since that rank is even, \(E\) contains a nondegenerate \(d\)-dimensional subspace \(W\).

Choose positive odd representatives \(u_i\) of the weights. On \(W\), Lucas’ theorem gives the target indicator exactly:
\[
\mathbf1_{\sum_i u_ix_i\equiv q\pmod{2q}}
=\binom{\sum_i u_ix_i+q-2}{d}\pmod2.
\]
The multilinear polynomial on the right has degree at most \(d\), with coefficient \(1\) on every degree-\(d\) monomial: extract the coefficient of \(z^d\) in
\[
(1+z)^{q-2}\prod_i\bigl(1+x_i((1+z)^{u_i}-1)\bigr),
\]
using that each \(u_i\) is odd. Now sum over \(W\). Lower-degree monomials contribute zero modulo two. If \(A\) is a basis matrix for \(W\) with basis vectors as rows, a degree-\(d\) monomial indexed by \(I\) contributes \(\det A_I\): it counts selections whose coordinates on \(I\) are all one. Thus the parity of the target count is
\[
\sum_{|I|=d}\det A_I
=\sum_{|I|=d}(\det A_I)^2
=\det(AA^\top)=1
\quad\text{in }\mathbb F_2.
\]
The last equality is nondegeneracy. Hence some even core subset of size \(m\) hits the target. Since \(m\le L<t\) and \(r\ge t/2\), it can be completed with exactly \((t-m)/2\) standard pairs. The resulting height is zero because \(t\equiv q\equiv\sum u_i x_i\pmod{2q}\). Therefore \(N_t>0\).

The shorter seed attains the claimed maximum: XOR zero forces both or neither of the \(+1,-1\) terms on each basis mask, and the zero-mask terms contribute an integer between \(-(q-1)\) and \(q-1\). None is \(q\bmod 2q\).
