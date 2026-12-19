REPORT:

**The statement is false.** Take exactly 12 variables, \(\lambda=(22,20,18,16,14,12,10,8,6,4,2,0)\), and \(\alpha=(11,\ldots,11)\). Every gap is exactly 2, and
\[
\boxed{[x_1^{11}\cdots x_{12}^{11}t^{30}]\,P_\lambda(x;-t)
=-18\,757\,452\,859\,977\,172\,637\,621\,779.}
\]

The signed Schur computation gave the positive subtotal \(88\,483\,813\,936\,094\,549\,964\,849\,941\) and the absolute negative subtotal \(107\,241\,266\,796\,071\,722\,602\,471\,720\). An independent extraction from the defining alternant gave the same difference without using the signed Schur table.

**Reproducible alternant certificate.** Let \(\Delta_m=\prod_{i<j}(x_i-x_j)\) and \(C(e;a)=[x^a]A(x^e)/\Delta_m\). Sort \(e\) decreasingly with sign; repeated entries give zero. For strictly decreasing \(e\) of length \(m\), compute
\[
C(e;a)=
\sum_{\substack{e_i>f_i\ge e_{i+1}\ (1\le i<m)\\
|f|=|e|-(m-1)-a_m}}
C(f;(a_1,\ldots,a_{m-1})),
\qquad C((e_1);(a_1))=\mathbf1_{e_1=a_1},
\]
where \(|e|\) denotes the sum of the entries. This is Vandermonde inversion in the requested direction: setting \(z=x_m\), subtract \(z^{e_i-e_{i+1}}\) times determinant row \(i+1\) from row \(i\), in ascending row order. The resulting row entries use the finite geometric expansion
\[
\frac{x^u-z^{u-v}x^v}{x-z}=\sum_{j=v}^{u-1}x^jz^{u-1-j}.
\]

Initialize \(L_{12}(e)=C(e;\alpha)\). For \(d=11,\ldots,1\), apply the following recurrence modulo \(t^{31}\). Sum over \(S\subseteq\{1,\ldots,d\}\), put \(q=|S|\), and let \(\mathbf1_S\) be its indicator vector:
\[
L_d(e)=
\begin{cases}
\displaystyle\sum_S t^q L_{d+1}\bigl(3d-q,\ e+\mathbf1_S\bigr),&d\text{ odd},\\[4pt]
\displaystyle\sum_S t^{d-q} L_{d+1}\bigl(e+2\mathbf1+\mathbf1_S,\ d-q\bigr),&d\text{ even}.
\end{cases}
\]
The arguments inside each \(L_{d+1}\) are concatenated exponent vectors. The odd step removes the largest staircase entry from the raw numerator, choosing \(t x_j\) on \(q\) incident pairs. The even step removes the smallest entry, choosing the left endpoint on \(q\) pairs. Thus \([t^{30}]L_1((0))\) extracts exactly the witness above; the target exponent before the Vandermonde monomial shift is \(\alpha+\rho=(22,21,\ldots,11)\).

**Extent of the failure.** All 67 degrees were computed at the center and at all 39 requested nearby dominant contents. At the center, precisely degrees **30–36** are negative; the other 60 are strictly positive. Degrees **30–35 are negative at every one of the 40 contents**, and degree 36 is negative at 27. Across all 2,680 coefficients, **267 are negative, 157 zero, and 2,256 positive**. The independent alternant computation covered all 26 representatives under \(\alpha\mapsto22\mathbf1-\operatorname{reverse}(\alpha)\); this symmetry preserves the polynomial’s coefficients because the staircase is its own rectangle complement.
