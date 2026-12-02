REPORT:

**Conjecture 4 is false.** Take \(n=5\), \(\sigma=1\), \(\tau=3/2\), and \((3,2)\succcurlyeq(3,1,1)\). Write \(Q_\nu^\tau=P_\nu(x;\tau)/P_\nu(\mathbf1_5;\tau)\) and \(F_\tau=Q_{(3,2)}^\tau-Q_{(3,1,1)}^\tau\). The specialization \(\phi(e_j)=1\) for \(1\le j\le5\) gives **\(\phi(F_{3/2})=1/4522>0\)**, whereas every product eligible for a Schur-semiring representation of \(F_{3/2}\) has value at most zero.

**Why the sign is forced.** By homogeneity, retain only degree-five products. Since \(F_\tau(\mathbf1_5)=0\), every retained product with positive coefficient must contain a difference: products without one evaluate to \(1\), and products with one evaluate to \(0\). A nonzero normalized Schur difference has positive lexicographic leading coefficient and leading exponent equal to its upper partition. That partition has first part at least \(2\), since a column is minimal in dominance. Two difference factors would therefore give a leading first exponent at least \(4\). Such a product cannot occur: all products have positive leading coefficients, so the lexicographically largest leading monomial survives, while \(F_\tau\) has leading exponent \((3,2,0,0,0)\) by (2.10). Thus every retained product contains **exactly one** difference.

Through degree five, \(\phi(s_\nu)=1\) for a column and \(0\) otherwise. Indeed, \(\phi(e_k)=1\) for columns, while \(\phi(h_2)=\cdots=\phi(h_5)=0\) by the elementary–complete generating function identity. For a noncolumn of size at most five, this makes the first row of its Jacobi–Trudi determinant zero. Hence every normalized Schur has nonnegative value, and every nonzero dominance difference has nonpositive value. Multiplicativity gives the required sign for each retained product.

**Exact Jack calculation.** Newton’s identities give \(\phi(p_r)=(-1)^{r-1}\) for \(r\le5\). On a homogeneous power-sum monomial of degree five, this is \((-1)^5\) times the specialization \(p_r=-1\). The rank evaluation in the proof of Proposition 3.12 can be used at rank \(-1\) by polynomial identity: setting every \(p_r=N\) gives a polynomial in \(N\), agreeing with rank evaluation at every integer \(N\ge5\). Consequently, with \(c_{ij}=j-1-\tau(i-1)\),
\[
\phi(Q_\nu^\tau)=\prod_{(i,j)\in\nu}\frac{\tau-c_{ij}}{5\tau+c_{ij}}.
\]
At \(\tau=3/2\), the four shared boxes contribute
\[
\frac15\cdot\frac1{17}\cdot\frac{-1}{19}\cdot\frac12=-\frac1{3230}.
\]
The remaining box contributes \(2/7\) for \((3,2)\) and \(1\) for \((3,1,1)\). Thus \(\phi(F_{3/2})=(-1/3230)(2/7-1)=1/4522\), contradicting semiring membership.

Keeping the same shapes and \(\sigma=1\), the product simplifies to
\[
\phi(F_\tau)=
\frac{(\tau-1)(2-\tau)(\tau+1)}
{5(4\tau+1)(5\tau+1)(5\tau+2)}.
\]
The same certificate therefore disproves (4.5) for every \(1<\tau<2\).
