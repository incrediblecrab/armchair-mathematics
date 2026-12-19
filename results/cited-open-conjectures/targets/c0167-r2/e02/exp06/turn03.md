REPORT:
**No counterexample exists in this switching family.** Exact quotient computations certified nonviolation for all 6,778 parameter tuples tested. The switch strictly lowered the Randić index in at least 6,723 of them, but not enough to violate the conjecture. The following exact bounds explain why this holds for **every** admissible parameter tuple and both mates.

Put \(s=b+c\), \(k=t+2a\), \(h=k-1\), and \(u=as/k\). The graph has \(2k\) vertices. We show that
\[
\lambda_2+1<k-u<k-\frac{5as}{8h}\le R.
\]

**Spectral bound.** Write \(M=A_{\rm adj}+I\), and restrict its Rayleigh quotient to the codimension-one subspace where the coordinates on \(A\cup B\) sum to zero. The outside and inside diagonal blocks have largest eigenvalues \(t\) and \(2a\). For the cross block, use the three contrasts \(++--,\ +-+-,\ +--+\) on the four inner halves, normalized by \(2\sqrt a\). All remaining inner directions in the restriction are annihilated by the cross block. The computed Gram matrix on these contrasts is
\[
\operatorname{diag}\bigl(a(2t-s),ab,ac\bigr).
\]
Switching negates the cross block on this subspace, so its restricted norm is \(\sqrt{a(2t-s)}\) for either mate. By min–max, \(\lambda_2+1\) is at most the larger eigenvalue \(r\) of
\[
\begin{pmatrix}t&\sqrt{a(2t-s)}\\ \sqrt{a(2t-s)}&2a\end{pmatrix}.
\]
Its characteristic polynomial is \(x^2-kx+as\). Thus \(0<r<k\) and \(k-r=as/r>as/k=u\).

**Randić bound.** All outside degrees equal \(h\). On the four inner halves the degree deviations from \(h\) are \((s,0,-c,-b)\) for one mate and their negatives for the other. Set \(z_v=d_v^{-1/2}-h^{-1/2}\). No edge joins deviations of opposite signs, so \(z_vz_w\ge0\) on every edge. The exact deficit identity gives
\[
k-R=\frac12\sum_{vw\in E}(z_v-z_w)^2
 \le\frac12\sum_v d_vz_v^2
 =\frac12\sum_v\bigl(\sqrt{d_v/h}-1\bigr)^2.
\]
For \(0\le x\le1\), \((\sqrt{1+x}-1)^2\le x/4\) and \((\sqrt{1-x}-1)^2\le x\). The positive and negative degree deviations each total \(as\) in magnitude, and \(s\le t<h\). Hence \(k-R\le5as/(8h)<as/k\), where the strict inequality uses \(k\ge5\).

The near-equality trend is genuine. Compressing \(M\) to the normalized indicators of the two original cores (exchanging \(A,B\) for the switched mate) gives \(\left(\begin{smallmatrix}k&u\\u&k-2u\end{smallmatrix}\right)\), so \(\lambda_2+1\ge k-(1+\sqrt2)u\). Consequently the positive margin tends to zero for fixed \(a,b,c\) as \(t\to\infty\), but never crosses zero. This rules out the proposed family, not counterexamples elsewhere.
