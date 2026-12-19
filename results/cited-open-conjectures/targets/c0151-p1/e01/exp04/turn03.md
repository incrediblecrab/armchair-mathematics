REPORT:

**No counterexample exists in the proposed family.** For every positive integer weight table with equal diagonal weights, the switched graph has \(\omega=3\) and satisfies \(s^+<4n^2/9\). The constant is sharp: three equally heavy off-diagonal cells in one row make \(s^+/n^2\) approach \(4/9\) from below. This rules out the hypothesis, not counterexamples among other graphs.

**Exact certificate.** Write \(d\) for the common diagonal weight, \(w\) for the total off-diagonal weight, and \(n=w+4d\). Exact enumeration of the switched 16-cell graph gave 32 triangles and no \(K_4\); independent-cell blow-up therefore preserves \(\omega=3\). The switching matrix \(Q\), equal to \(J_4/2-I_4\) on the diagonal cells and the identity elsewhere, commutes with \(D\). Thus the switched blow-up has the spectrum of \(B=\sqrt D\,R\sqrt D\), plus zeros. The rook spectrum \(6,2^{(6)},(-2)^{(9)}\) confirms that exactly seven eigenvalues contribute to \(s^+\).

**If no off-diagonal triangle carries more than \(5w/6\):** let \(E\) be the ordered off-diagonal edge mass, counting each edge \(ij\) twice with weight \(x_ix_j\). Transferring weight between two nonadjacent cells makes \(E\) affine, so one can empty one of them without decreasing \(E\). Repeating ends with all weight on a clique, contained in one of the eight off-diagonal triangles. Along this continuous path some triangle first reaches mass \(t=5w/6\).

At that point let its weights be \(a\ge b\ge c\), and let \(u=w/6\) be the outside mass. Each outside cell sees at most one triangle cell. The outside graph is 3-colorable by \(j-i\bmod4\), so its ordered edge mass is at most \(2u^2/3\). Hence the original \(E\) satisfies
\[
E\le t^2-a^2-b^2-c^2+2ua+\tfrac23u^2
 \le t^2-\tfrac13(t-u)^2+\tfrac53u^2
 =\tfrac{16}{27}w^2.
\]
The unswitched blow-up is 4-colorable, so Ando–Lin gives \(s^+\le\tfrac34\operatorname{tr}(B^2)=\tfrac34(E+4dw)\). The certified margin is
\[
\tfrac49n^2-s^+\ \ge\ \tfrac19d(64d+5w)>0.
\]

**If a triangle carries mass \(t=5w/6+h\), \(h\ge0\):** by symmetry take it to be the three off-diagonal cells of row 0, indexing rows and columns from 0. Put \(p_k=e_k-\mathbf1/3\) for \(k=1,2,3\). Form a matrix \(V\) with row \(p_{j-i\bmod4}\) at off-diagonal cell \((i,j)\), row \(-p_k\) at \((k,k)\) for \(k=1,2,3\), and zero at \((0,0)\).

For \(F=R+VV^\top\), exact rational multiplication gave \(F_{ij}^2\le4/9\) between off-diagonal cells. The sum of squared entries from an off-diagonal cell to the four diagonal cells is \(4/3\) on the heavy triangle and at most \(4\) elsewhere; the diagonal block has squared Frobenius norm \(2\). Since \(s^+\) is the squared Frobenius distance from \(B\) to the negative semidefinite cone, using \(-\sqrt D\,VV^\top\sqrt D\) as a comparison gives
\[
s^+\le \tfrac49w^2+2d\bigl(\tfrac43t+4(w-t)\bigr)+2d^2,
\qquad
\tfrac49n^2-s^+\ge \tfrac29d(23d+24h)>0.
\]

For the limiting experiment, give the three off-diagonal cells of row 0 weight \(k\) and every other cell weight 1. They induce \(K_{k,k,k}\), so
\[
\frac{4k^2}{(3k+13)^2}\le\frac{s^+}{n^2}<\frac49.
\]
At \(k=10{,}000\), exact isolation of the seven positive roots enclosed \(s^+/n^2\) in \([444192,444193]/10^6\).
