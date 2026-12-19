REPORT:

No counterexample. The shifted divided-power estimate holds term by term in the heat kernel, and it propagates through KdV and double string. This gives the all-genus upper bound \(\nu_p(D_g)\le\lfloor 2g/(p-1)\rfloor\). Combined with the supplied one-tail lower certificate, it gives equality for every \(g\ge2\) and prime \(p\ge5\).

**Exact computation.** The off-diagonal heat recursion recovered \(R_2=u^2/2+\epsilon^2u_{xx}/12\) and verified the normalized Lenard identity
\[
(2k+1)\partial_xR_{k+1}
=\left(\tfrac{\epsilon^2}{4}\partial_x^3+2u\partial_x+u_x\right)R_k
\]
for \(0\le k\le18\). All 32,172 nonzero shifted divided-power coefficients through \(R_{19}\) satisfied the proposed bound. Independently, direct chamber integration agreed exactly with the min-component expansion on 856 labeled Wick diagrams and all 2,045 of their split branches. Stress cases included 25 parallel edges and a genus-15 diagram with 144 branches.

At the first previously unresolved pair, KdV followed by double string gave the eligible integral
\[
\left\langle\tau_2^7\tau_{36}\right\rangle_{15}
=\frac{8421581093090113}{562284798892296351252480000000}.
\]
It has denominator exponent \(7\) at \(5\), with \(15^7\langle\tau_2^7\tau_{36}\rangle_{15}\equiv4\pmod5\). This integral attains the predicted exponent; the upper bound below, not the single integral, rules out exponent \(8\).

**Why the coefficient bound holds beyond the computation.** Write the normalized diagonal heat kernel of \((\epsilon^2/2)\partial_x^2+u\) as \(\sum_kR_kt^k\). Its identification with the normalized KdV polynomials holds in every order: the diagonal resolvent \(G(z)\), being proportional to a product of two homogeneous solutions, satisfies
\[
\tfrac{\epsilon^2}{4}G'''+2(u-z)G'+u'G=0.
\]
Laplace transformation of the unnormalized heat kernel weights \(R_k\) by \(\Gamma(k+\tfrac12)z^{-k-1/2}\) up to a common factor. Comparing coefficients gives exactly the Lenard identity above, with \(R_0=1\) and zero integration constants at the zero potential.

In the bridge formula, tilting by the unit linear potential gives scalar \(\exp(\epsilon^2t^3/24)\), mean \(\epsilon^2t^2s(1-s)/2\), and covariance \(\epsilon^2t(\min(s,r)-sr)\). For a coefficient of \(\prod_j y_j^{m_j}/m_j!\), the potential insertions can be treated as labeled: grouping the Taylor expansion by jet orders has already accounted for the vertex factorials.

Consider a Wick term with \(H\) mean or covariance factors, before the scalar. A mean multiplicity \(a\) or loop multiplicity \(b\) contributes \(a!\) or \(b!\) in the denominator, apart from powers of two; its vertex carries at least \(s^a\) or \(s^b\), respectively. For \(m\) parallel edges, selecting \(k\) minima and \(r=m-k\) product terms changes \(1/m!\) to \(1/(k!r!)\). On an ordered chamber assign \(k!\) to the earlier endpoint, which carries its \(k\)-th power. Assign \(r!\) **once**, to either endpoint, even if the endpoints lie in different min-components. These assignments use distinct power factors. Thus at a vertex of monomial degree \(e\), the product of its assigned factorials divides \(e!\).

Consequently, after expanding the \((1-s)\) factors and ignoring powers of two, each chamber integrand is an integer combination of divided-power monomials. On a component \(C\) of \(v_C\) vertices and total degree at most \(D_C\), its ordered integral has denominator dividing \((D_C+v_C)!\): successive integration raises a divided-power index by one, and multiplication of divided powers has integer binomial coefficients.

If \(K\) minima were selected in total, then \(\sum_C D_C\le2H-K\), while \(\sum_C(v_C-1)\le K\) because the min-edges connect each component. Legendre therefore bounds the total denominator loss by
\[
\sum_C\nu_p((D_C+v_C)!)
\le\frac{\sum_C(D_C+v_C-1)}{p-1}
\le\frac{2H}{p-1}.
\]
The scalar’s genus-\(j\) coefficient \(1/(24^j j!)\) costs at most \(2j/(p-1)\) for \(p\ge5\). Taking the integer part gives the claimed coefficient bound at total genus \(h=H+j\).

**Passage to \(D_g\).** The bound is preserved by multiplication and by \(\partial_{y_j}\), which lowers a divided-power index without division. Hence it is preserved by \(\partial_x=\sum_j(y_{j+1}+\delta_{j0})\partial_{y_j}\) and by each KdV jet flow
\[
\partial_{t_d}=\sum_{j\ge0}(\partial_x^{j+1}R_{d+1})\partial_{y_j}.
\]
The Witten–Kontsevich initial condition is \(u(x)=x\), so at the time origin all shifted jets vanish. Evaluation selects the constant coefficient and therefore bounds every genus-\(g\) correlator with two added zero marks.

Finally, distinguish one labeled exponent \(a_1\), raise it by two, and apply string twice. Lowering that mark both times gives the target with coefficient **one**. Every other nonzero term has strictly smaller \(\sum_{i>1}a_i\). Induction on this sum, allowing nonnegative exponents throughout, recovers every eligible integral without division. Thus no eligible denominator can exceed the conjectured exponent, while the logged lower certificate attains it.
