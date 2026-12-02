REPORT:

**No counterexample occurs in this family.** For every integer \(m\ge 0\), the rank-7 wheel enlarged by \((m,m^2,m)\) generic points on three consecutive triangle lines has **six distinct negative dual Chow zeros**.

Write \(H_m^*(x)=(1+x)^6G_m(x/(1+x)^2)\). The exact computation gives
\[
G_m(y)=
\begin{pmatrix}1&m&m^2&m^3&m^4\end{pmatrix}
\begin{pmatrix}
126&6545&26229&7028\\
126&6226&24068&6266\\
94&4587&17556&4532\\
62&3098&11996&3126\\
15&784&3074&804
\end{pmatrix}
\begin{pmatrix}1\\y\\y^2\\y^3\end{pmatrix}.
\]

**Exact root certificate.** In ascending powers of \(m\), the coefficients of \(G_m(-1)\) are \((12782,11702,8531,5834,1501)\), while those of \(125G_m(-1/5)\) are \((-23758,-25826,-19677,-12846,-3159)\). Since the leading and constant coefficients in \(y\) are positive, \(G_m\) has one root in each of
\[
(-\infty,-1),\qquad (-1,-1/5),\qquad (-1/5,0)
\]
for every real \(m\ge0\). Each such root \(y\) gives two distinct negative reciprocal roots of \(x^2+(2-1/y)x+1=0\). Thus the same two separators certify the entire unbounded family.

To obtain the matrix, I enumerated flats at all eight corners using exact ranks: adjoining \(e_i+t e_{i+1}\) to a set gives the maximum of the two ranks obtained by adjoining either endpoint spoke, by minor expansion in the fresh indeterminate \(t\). I computed the corner cubics from flag counts using Theorem 4.9 and checked each resulting \(H^*\) against the defining incidence-algebra inversion at \(x=-3,-2,\ldots,3\), which determines it in degree six.

Corner interpolation is exact: before a flag contains an entire enlarged line, it can single out at most one new point on that line. Deleting the unselected new points preserves every flat’s span, since a flat containing the whole line already contains both endpoint spokes. Conversely, by genericity, closure restores deleted points only on fully contained lines. Each flag count is therefore separately affine in the three multiplicities. This rules out the proposed counterexample mechanism, not Conjecture 7.3 in general.
