REPORT:

**The two-length tuning hypothesis is ruled out.** For the Cayley sum of any two lattice boxes with common coordinate axes, in every dimension, \(h^*(-1)=0\) implies that \(h^*(t)/(1+t)\) has nonnegative coefficients. This excludes the entire proposed family, not just the parameter grid. It does not settle the ordinary question for other IDP polytopes.

**Exact grid result.** Of the 225 specified \((p,q,b,L)\), 224 admit no real \(X,Y\ge1\) satisfying the root equation. The sole exception is \((4,4,6,2)\). With \(u=X-1,\ v=Y-1\), its equation reduces to
\[
231083u+29717v=451120.
\]
Only \(u=0,1\) are possible for nonnegative integers, and neither gives integral \(v\). Thus **none of the 225 patterns even attains the root** for positive integer side lengths.

**Certificate for arbitrary side lengths.** Let \(n\) be the number of box coordinates after deleting those zero at both endpoints. At height \(j\) in \((r+j)Q\), a coordinate with endpoint lengths \(a,b\) contributes \(1+ar+bj\). If \(a\ge1\), write this as \((r+1)+(a-1)r+bj\); otherwise write it as \((j+1)+(b-1)j\). Expanding and summing over \(r,j\ge0\), then multiplying by \((1-t)^{n+2}\), expresses \(h^*\) as a nonnegative integer combination of products \(F_{s,k}F_{n-s,\ell}\), where
\[
F_{s,k}(t)=(1-t)^{s+1}\sum_{r\ge0}r^k(r+1)^{s-k}t^r.
\]

The key is that each \(F_{s,k}\) is a nonnegative integer sum of terms \(P=t^u(1+t)^v\) with \(u+v\le s\) and \(|2u+v-s|\le1\). This decomposition was checked against **all 2,145 exact numerators through \(s=64\)** and follows in every degree by induction. Start with \(F_{0,0}=1\). Multiplying the counting sequence by \(r+e\), \(e\in\{0,1\}\), sends a numerator term \(P\) to
\[
t(1-t)P'+[e+(s+1-e)t]P
=2v\,t^{u+1}(1+t)^{v-1}+P(A+Bt),
\quad A=u+e,\quad B=s+1-e-u-v.
\]
The first term is omitted when \(v=0\). Both \(A,B\) are nonnegative. Extract \(\min(A,B)(1+t)\) from \(A+Bt\). As \(s\) increases by one, the first term and the extracted term preserve the offset \(\delta=2u+v-s\). A leftover constant lowers it by one; a leftover multiple of \(t\) raises it by one. Since \(B-A=1-2e-\delta\), neither shift can take \(\delta\) outside \([-1,1]\). All new degrees are at most \(s+1\), completing the induction.

In a product of two such terms the offsets add, so every resulting \(t^u(1+t)^v\) satisfies \(|2u+v-n|\le2\). Terms with \(v>0\) already divide by \(1+t\) nonnegatively. The remaining monomials satisfy \(|2u-n|\le2\), so they occupy **at most three consecutive degrees**. Write their sum as \(t^a(c_0+c_1t+c_2t^2)\), padding with zeros. If \(h^*(-1)=0\), this sum also vanishes at \(-1\), forcing \(c_1=c_0+c_2\). Its quotient is \(t^a(c_0+c_2t)\), again nonnegative.
