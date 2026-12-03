REPORT:
Neither `answer_P` nor `answer_notP` is proved. I computed the exact certificate bound on a two-parameter family in \(T_4\). It shows that \(E_2\) is **not locally closed** in \(T_4\): a degree-two certificate exists on a dense open part of the family and at one exceptional point, but other points require degree four.

More generally, fix \(m\ge2\), set \(b=m^2\), and take
\[
D=\partial_{x_4},\qquad s_{a,c}=x_4+(a x_1+c x_2^m)^m,\qquad (a,c)\in\mathbb C^2.
\]
This defines a morphism to \(T_b\): the degree bound holds, \(D^2(x_i)=0\), and \(D(s_{a,c})=1\). The **least** \(M\) admitting the requested generators and certificates is
\[
\begin{array}{c|c}
\text{Parameters}&\text{Least }M\\ \hline
a\ne0&m\\
a=0,\ c\ne0&m^2\\
a=c=0&1
\end{array}
\]

For the upper bounds when \(a\ne0\), take \(g=(a x_1+c x_2^m,x_2,x_3)\). The four reconstruction polynomials are
\[
h(t)=\big((t_1-c t_2^m)/a,\ t_2,\ t_3,\ -t_1^m\big).
\]
When \(a=0\), take \(g=(x_1,x_2,x_3)\); the fourth reconstruction polynomial is \(-c^m t_2^{m^2}\), and the first three are linear.

For sharpness, any certificate induces a surjection \(\mathbb C[t_1,t_2,t_3]\to R/(s_{a,c})\) sending \(t_j\) to \(\bar g_j\), because the \(h_i\) reconstruct every \(\bar x_i\). The target is \(\mathbb C[\bar x_1,\bar x_2,\bar x_3]\), so the map is injective too: three algebraically dependent generators could not generate a field of fractions of transcendence degree three. Consequently,
\[
h_4=-(a h_1+c h_2^m)^m
\]
is an identity of polynomials in \(t\). Away from the origin the inner polynomial is nonconstant, since its image is \(a\bar x_1+c\bar x_2^m\). Thus \(\deg h_4\ge m\). When \(a=0,\ c\ne0\), the identity gives \(\deg h_4=m^2\deg h_2\ge m^2\). At the origin \(h_1\) must still be nonconstant.

It follows that for \(m\le M<m^2\) the pullback of \(E_M\) is exactly \(\{a\ne0\}\cup\{(0,0)\}\). This is dense but not open, since its complement is a punctured line. Hence it is not locally closed, and neither is \(E_M\), as pullback preserves local closedness.

For general inputs there is an exact elimination test. On the stratum \(\deg s=e\), fix \(M\ge1\) and put \(L=M^2\). For indeterminate degree-\(\le M\) polynomials \(g_j\), form a coefficient matrix in the monomial basis of \(R_{\le L}\) with columns
\[
g^\alpha\quad (|\alpha|\le M),\qquad s x^\beta\quad (|\beta|\le L-e).
\]
Omit the second group if \(L<e\). Reconstruction is equivalent to appending \(x_1,\ldots,x_4\) without increasing rank: the first group encodes \(h_i(g)\), and any nonzero difference \(x_i-h_i(g)\) divisible by \(s\) has quotient of degree at most \(L-e\). Thus rank minors followed by quantifier elimination on the coefficients of \(g\) test \(E_M\) without replacing it by its closure.

The obstruction to taking this family further is exact: every slice of the graph form \(x_4+q(x_1,x_2,x_3)\) with \(\deg q\le b\) already lies in \(E_b\), using the first three coordinates as generators. The jumps above therefore do not give noncoverage for every \(M\) at any one fixed \(b\).
