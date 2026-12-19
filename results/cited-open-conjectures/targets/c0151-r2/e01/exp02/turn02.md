REPORT:

**No counterexample exists in the proposed family.** Let \(d>0\) be the common diagonal cell size and \(S\) the sum of the twelve off-diagonal sizes, so \(n=4d+S\). Exact symbolic computation gives the certificate
\[
4n^2-9s^+\ \ge\ 64d^2+2dS\ >0.
\]
The switched base has exactly 32 triangles and no \(K_4\), by enumeration. Replacing its vertices by nonempty independent cells preserves its clique number, so \(\omega=3\). Thus (3) holds strictly for every positive integer choice, and the certificate also rules out a violation in the positive-real weight relaxation.

**Derivation.** Let \(A\) be the switched base adjacency matrix and \(W\) the diagonal size matrix. The blow-up has the spectrum of \(M=W^{1/2}AW^{1/2}\) plus zeros. Rotate the four diagonal coordinates into the unit constant vector and three unit contrasts, one for each partition of \(\{0,1,2,3\}\) into two pairs. Each contrast is \(+1/2\) on one pair and \(-1/2\) on the other. An off-diagonal cell couples to the constant direction and to exactly one contrast, both with squared coupling \(d\,w_{ij}\).

Delete the constant direction to obtain the principal compression \(C\). The off-diagonal cells split into three independent groups according to the pairing containing \(\{i,j\}\). Assign each contrast cyclically to a group other than the one it sees. This gives \(C\) three zero diagonal blocks. If \(E\) is the sum of \(w_u w_v\) over edges between off-diagonal cells, the exact trace identities are
\[
\operatorname{tr}M^2-\operatorname{tr}C^2=2dS,\qquad
\operatorname{tr}C^2=2dS+2E.
\]
Also \(E\le S^2/3\): for group masses \(a,b,c\), it is at most \(ab+bc+ca\le (a+b+c)^2/3\).

For completeness, three zero diagonal blocks imply \(s^+(C)\le \tfrac23\operatorname{tr}C^2\), even with signed entries. Indeed, let \(P=C_+\) and \(D\) be its block-diagonal part. Block Cauchy–Schwarz gives \(P\preceq3D\), hence \(\|P\|_F^2\le3\|D\|_F^2\). Since \(\langle D,C\rangle=0\),
\[
\|P\|_F^2=\langle P-D,C\rangle
\le \sqrt{\tfrac23}\,\|P\|_F\|C\|_F.
\]
Interlacing ensures the squared sum of negative eigenvalues cannot increase on compression. Consequently
\[
s^+(M)\le 2dS+s^+(C)
\le \tfrac{10}{3}dS+\tfrac43 E
\le \tfrac{10}{3}dS+\tfrac49 S^2,
\]
which yields the stated certificate.

**The threshold is sharp but unattained.** Give the three off-diagonal cells in one row sizes \((t,t+1,t+2)\) and every other cell size \(1\). After division by \(t\), the limiting quotient has characteristic polynomial \(x^{13}(x-2)(x+1)^2\), while \(n/t\to3\). Hence \(s^+/n^2\to4/9\) from below. The heavy-row trend is genuine, but no finite parameter crosses the threshold. This rules out the hypothesis, not counterexamples outside this family.
