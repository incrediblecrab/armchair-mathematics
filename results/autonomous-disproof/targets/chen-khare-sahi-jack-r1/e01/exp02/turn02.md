REPORT:

**The first-order separation problem is infeasible for both \(r=2\) and \(r=3\).** No functional nonnegative on the Schur semiring and vanishing at the endpoint can pair negatively with either derivative.

Write \(F_r(t)\) for the proposed difference at \(\tau=1/t\), \(S_\nu=s_\nu/s_\nu(\mathbf1_4)\), and \(D_{u,v}=S_u-S_v\), omitting trailing zeros in partition labels. The triangular Jack recurrence gives the exact endpoint
\[
F_r(0)=E_3^{\,r-1}(E_2E_1-E_3)=\tfrac56 E_3^{\,r-1}D_{21,111},
\qquad E_j=e_j/\tbinom4j.
\]
Enumerating the degree-six and degree-nine products gave 121 and 1,146 products, respectively. The exact infeasibility certificates need only single dominance-cover differences:
\[
\begin{aligned}
F'_2(0)+\tfrac{101}{84}F_2(0)
 &=\tfrac{25}{21}D_{321,222}+\tfrac5{168}D_{3111,2211},\\
F'_3(0)+\tfrac{40}{9}F_3(0)
 &=\tfrac{1925}{864}D_{432,333}+\tfrac{185}{288}D_{4311,4221}
   +\tfrac{95}{72}D_{4221,3321}+\tfrac{325}{864}D_{333,3321}.
\end{aligned}
\]
Applying any proposed \(h\) kills the endpoint term and leaves a nonnegative right-hand side, contradicting \(h(F'_r(0))=-1\). Thus neither plateau cover yields a counterexample by this test; the certificates do not decide membership at finite \(\tau\).
