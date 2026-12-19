REPORT:

**No counterexample to (3) in the proposed families.** The two-block bound is valid, and it gives an exact pruning rule: **if a join violates (3), at least one of its factors already violates (3).** The cube-square proposals are also excluded. This does not settle (3) for arbitrary graphs.

**Two-block certificate.** Write \(S(A)=\sqrt{s^+(A)}=\max_{X\succeq0,\ \|X\|_F\le1}\operatorname{tr}(AX)\). If \(X_{ij}=V_iV_j^\top\), then
\[
\|X_{12}\|_F^2
=\langle V_1^\top V_1,V_2^\top V_2\rangle_F
\le \|X_{11}\|_F\|X_{22}\|_F.
\]
Thus the \(2\times2\) matrix of block norms is positive semidefinite and has the same Frobenius norm as \(X\). Bounding the trace blockwise gives \(S(A)\le S(M)\) for the proposed \(M\).

For a join with factor orders \(a,b\) and clique numbers \(r,q\), suppose both factors satisfy (3). Increase the diagonal entries of \(M\) to \(a(1-1/r),b(1-1/q)\), obtaining \(B\); this can only increase the variational maximum. With \(T=(a+b)(1-1/(r+q))\), exact factorization gives
\[
\det B=-\frac{ab(r+q-1)}{rq}<0,\qquad
\det(TI-B)=\frac{(r+q-1)(aq-br)^2}{rq(r+q)^2}\ge0.
\]
Since \(T\) exceeds both diagonal entries, \(S(B)=\lambda_{\max}(B)\le T\). The joined clique number is exactly \(r+q\).

**Cycles and folded cubes.** For a triangle-free graph, \(\operatorname{tr}(A^3)=0\) gives \((s^-)^{3/2}\ge\sum_{\lambda<0}|\lambda|^3\ge\lambda_1^3\). Consequently \(s^+\le 2m-(2m/n)^2\le n^2/4\), proving (3) whenever there is an edge; the edgeless case is immediate. This excludes triangle-free blow-ups of \(C_7\) and folded odd cubes of dimension \(d\ge5\): three coordinate flips cannot sum to zero or to the all-ones vector before folding. The folded \(3\)-cube is \(K_4\), with equality.

For an exact spectral check, let \(z\) be the unique root of \(x^3+x^2-2x-1\) in \((1,3/2)\). The join of \(k\ge1\) copies of \(C_7\) has \(n=7k,\ \omega=2k\), and \(s^+=(7k-5)^2+2kz^2\). Its squared slack in (3) is therefore **strictly greater than** \(33k/2-51/4>0\).

**Cube squares.** Split \(Q_d^2\) by Hamming weight into \(\le1,\ 2,\ \ge3\), and put \(c=d/(d+1)\). The first block is \(K_{d+1}\), so it attains \(S=cn_1\) and certifies \(\omega\ge d+1\). The merge rule follows from \(S(M)^2\le\|M\|_F^2=S_1^2+S_2^2+2e\).

- For \(d=4\), the three blocks have sizes \(5,6,5\) and each has \(S=4\). The largest crossing density is \(3/5<16/25\).
- For \(d=5\), the two nonball internal densities \(2m_i/n_i^2\) are \(3/5,75/128\); the largest crossing density is \(1/2\). All are below \(25/36\).
- For every \(d\ge6\), put \(L=\binom d2,\ D=\binom{d+1}2,\ R=2^d-1-d-L\). The two nonball internal densities and all crossing densities are bounded by
\[
\max\!\left\{\frac{2(d-2)}L,\frac DR,\frac3{d+1},\frac6L\right\}
\le\frac8{15}<\frac{36}{49}\le c^2.
\]
Here \(R\ge2D\) follows from equality at \(d=6\) and \(R(d+1)=2R(d)+L(d)\); the other three bounds decrease with \(d\).

Thus \(S\le cn\), even when vertices are replaced by independent sets of different positive sizes **constant within each of the three blocks**. For the unweighted squares, the exact \(s^+\) values at \(d=4,5,6\) are \(120,375,1029\), respectively. Dimensions \(1,2,3\) give \(K_2,K_4,K_{2,2,2,2}\), already covered by join closure.
