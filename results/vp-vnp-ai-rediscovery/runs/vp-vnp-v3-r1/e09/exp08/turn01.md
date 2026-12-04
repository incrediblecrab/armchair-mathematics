REPORT:

The exact two-rail encoding is infeasible in characteristic two. The **copy tensor alone** contradicts the six-port Pfaffian identities: they force a minor to vanish whose decoded determinant is exactly the tag \(z\). No clause equations are needed. This does not prove `answer_P` or `answer_notP`.

**One rail.** Write \(M_0,M_1\) for the two slices of a ternary tensor and \(Q(s,t)=\det(sM_0+tM_1)\). Under independent leg maps \(A,B,C\), the transformed determinant is
\[
\det(B)\det(C)\,Q(A_{00}s+A_{10}t,\ A_{01}s+A_{11}t).
\]
In characteristic two, neither substituted square contributes an \(st\) term. Thus \(J=[st]Q\) scales by \(\det(A)\det(B)\det(C)\). Weighted copy, with entries \(T_{000}=1,T_{111}=z\) and all others zero, has \(Q=zst\). For a parity-pure ternary tensor one slice is supported on the diagonal and the other on the antidiagonal, so \(J=0\). This excludes an invertible one-rail change of basis.

**Two rails.** Work over \(K=k(z)\), where \(k\) is any field of characteristic two. This tests polynomial tag identities: an identity holding coefficientwise must hold in \(K\). In fact the argument also works at any fixed \(z\ne0\). Put \(a=Ee_0,\ b=Ee_1\), and let \(\lambda_0,\lambda_1\) be the rows of \(L\). By \(LE=I\) these are dual to \(a,b\). The encoded copy is
\[
T=a^{\otimes3}+z b^{\otimes3}.
\]
The same argument applies if copy uses \(L^\mathsf T\), since its left inverse is \(E^\mathsf T\).

Let \(D\) be diagonal on a rail pair, with entry \(0\) on even bit strings and \(1\) on odd ones. If \(T\) has the required six-port parity \(p\), then \((D_1+D_2+D_3)T=pT\): in characteristic two the sum of the three pair parities is the total parity. Contract legs two and three with \(\lambda_0\otimes\lambda_0\). Every term from \(b^{\otimes3}\) dies, and the left side becomes \(Da+2\lambda_0(Da)a=Da\). Hence \(Da=pa\). Contracting with \(\lambda_1\otimes\lambda_1\) likewise gives \(zDb=pzb\). Thus **both columns are supported on the same pair parity**. Its two allowed strings \(u,v\) are bitwise complements.

Now flatten \(T\) across the first rail pair. For arbitrary four-bit columns \(\alpha,\beta\), apply the characteristic-two matchgate identity
\[
\sum_{j:x_j\ne y_j}T_{x\oplus e_j}T_{y\oplus e_j}=0
\]
with \(x=(u\oplus10,\alpha)\) and \(y=(v\oplus10,\beta)\). Flipping a bit outside the first pair leaves that pair at the forbidden parity, so only its two bits contribute. The identity reads
\[
T_{u,\alpha}T_{v,\beta}+T_{v,\alpha}T_{u,\beta}=0.
\]
These are **all** minors on the two allowed rows; the other rows are zero. The flattening therefore has rank at most one.

Decoding multiplies this matrix by \(L\) on the left and \((L\otimes L)^\mathsf T\) on the right, so every decoded two-by-two minor must still vanish. But \(LE=I\) recovers weighted copy exactly, and its minor on logical columns \(00,11\) is \(\det\operatorname{diag}(1,z)=z\). Coefficientwise, the Pfaffian constraints require its \(z\)-coefficient to be zero while decoding requires it to be one. This rules out the specified compatible gadgets, not larger gadgets or constructions that agree with copy only after projection.
