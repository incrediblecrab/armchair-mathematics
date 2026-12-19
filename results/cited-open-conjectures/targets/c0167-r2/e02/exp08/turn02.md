REPORT:

**No counterexample exists in this family.** All 109,434 tested triples had an exactly certified positive gap \(R-\lambda_2-1\). For \(a=p=1\), the gap fell from \((0.464985232,0.464985233)\) at \(b=16\) to \((0.007812380,0.007812381)\) at \(b=65536\). The following certificate rules out a sign change for *any* admissible parameters.

On normalized cell indicators, the side-antisymmetric block of \(A+I\) is
\[
Q=\begin{pmatrix}0&\sqrt{ab}&\sqrt{ap}\\ \sqrt{ab}&b&0\\ \sqrt{ap}&0&1\end{pmatrix}.
\]
Write its eigenvalues as \(x\ge y\ge z\). The hub–ordinary principal block gives \(x>b\), and interlacing with \(\operatorname{diag}(b,1)\) gives \(y\ge1\). Hence \(z=b+1-x-y\le b-x\). The side-symmetric block is \(Q+\operatorname{diag}(2a,0,0)\), so rank-one interlacing puts \(x\) between its two largest eigenvalues. All nonquotient eigenvalues of \(A+I\) are \(0\) or \(1\), so \(x=\lambda_2+1\).

In \(A\), the eigenvalue \(z-1\) thus contributes at least \((1+x-b)^2\) to \(\operatorname{tr}(A^2)\). Within-cell differences on hubs and ordinary vertices supply another \(2(a+b-2)\) eigenvalues of \(-1\). Consequently,
\[
2m-\lambda_1^2-x^2
\ge (x-1)^2+(1+x-b)^2+2(a+b-2)-x^2
=(x-b)^2+2(a-1)>0.
\]
Thus \(m>(\lambda_1^2+x^2)/2\ge\lambda_1x\). The paper’s bound \(\lambda_1R\ge m\) now gives **\(R>\lambda_2+1\)** throughout the family, even when \(a\) and \(p\) vary with \(b\). This settles the proposed hypothesis, not the general conjecture.
