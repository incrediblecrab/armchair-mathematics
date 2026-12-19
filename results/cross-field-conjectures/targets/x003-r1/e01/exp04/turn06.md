REPORT:
**No counterexample found.** For every even \(N\) from 26 through 1536, the checkerboard-cover search covered all admissible \((a,b)\) up to coordinate reflections and interchange of \(y,z\): 57,066,282 parameter representatives. The exact maximum was \(1474/493=3-5/493\), attained at \((N,a,b)=(986,223,408)\), with systoles \(22\) and \(134/986\).

**Larger covers attain 3 exactly.** One reproducible example is \((N,a,b)=(1742,51,1390)\). Its checkerboard lattice has the following column basis \(R\), with \(D=|\det R|=3484=2N\):
\[
R=\begin{pmatrix}-10&5&8\\14&13&-6\\2&-8&14\end{pmatrix}.
\]
Put \(C=\operatorname{adj}(R)^T\), so \(C\mathbb Z^3=D\Lambda^*\). The first columns of \(R\) and \(C\) have lengths 26 and 402. To certify minimality, any vector at most that long has integer coefficients of magnitude at most \(26\cdot208/D<2\) in basis \(R\), or \(402\cdot14/D<2\) in basis \(C\), by the respective inverse matrices. Checking the 13 nonzero labels in \(\{-1,0,1\}^3\) up to sign gives minima 26 and 402. Thus the product is **\(26\cdot402/3484=3\)**, not a violation.

The search near equality also favored the conjecture. Of 973,586 tested deformation rays, 10,768 had eventual product exactly 3 and the rest were eventually below 3. The separate proposed all-scale equality certificate failed: on that ray the scaled-dual label \((1,0,-1)\) has length \(402t^2+44t-2\), strictly shorter than the proposed \(402t^2+60t-6\) for \(t\ge1\).

Checkerboard double covers therefore look unpromising as a source of a strict counterexample. These results do not prove the conjecture for all covers or all lattices.
