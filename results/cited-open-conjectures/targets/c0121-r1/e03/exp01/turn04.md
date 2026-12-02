REPORT:

**No counterexample. The two-binomial hypothesis is ruled out in the specified seed \(T\), even with arbitrary powers on the compatible factors of \(N\).** This does not settle seed independence in other seeds.

The exact Ptolemy search covered all **1,885** compatible squarefree \(N\) of degree at most four, or **209** after removing seed factors and absorbing \(p_{28},p_{47}\) into their powers. In the proposed \(p_{48}\) direction, none of the 3,924 nonempty cosets contained two \(q\)-indices separated by more than one. Only the \(p_{08}\) direction had three-term comparisons. Across its 310 centers and all 25 pairs \(t,v\in\{1/16,1/4,1,4,16\}\), the minimum tilted ratio was **3**. An exact finite slice attaining that ratio is
\[
M=p_{28}^{34}p_{47}^{34}p_{09}p_{19}p_{29},\qquad
\alpha=(2,33,-36,2,-34,35,q,-3).
\]
Its coefficients at \(q=31,32,33,34\) are \(4{,}005{,}540(1,3,3,1)\), and zero elsewhere.

**Why larger powers cannot expose a dip here.** Write the seed variables in the stated order as \(a,b,c,d,e,f,g,h\). Put \(A=p_{28}=A_0(1+t)\), \(B=p_{47}=B_0(1+v)\), where
\[
A_0=gb/c,\qquad B_0=f/e,\qquad t=af/(gb),\qquad v=d/f.
\]
Use six formal variables \((P,Q,R,J,K,L)\), subsequently evaluated at
\[
(g/A,\ A/(ah),\ g,\ f/A,\ AB/b,\ B).
\]
Exact Ptolemy expansion gives the following encoding of every eligible nonseed factor other than \(A,B\):

| Diagonal | \(18\) | \(09\) | \(19\) | \((1,10)\) | \((2,10)\) | \(29\) | \(38\) | \(27\) | \(37\) | \(57\) |
|---|---|---|---|---|---|---|---|---|---|---|
| Variables | \(P\) | \(R\) | \(PQR\) | \(PQ\) | \(Q\) | \(QR\) | \(J\) | \(K\) | \(JK\) | \(L\) |

Each entry contributes the sum of squarefree monomials on its listed variables, with \(P,R\) requiring \(Q\), and \(J\) requiring \(K\), whenever both variables of the requirement are listed. For example, \(PQR\) contributes \(1+Q(1+P)(1+R)\). The omitted prefactors are seed Laurent monomials, except that \(18,38\) each also contribute \(1+t\).

Let \(F(p,q,z,j,k,l)\) be the coefficient array of the product of these formal factors, repeated with their prescribed multiplicities. Replacing \(A,B\) by \(A_0,B_0\) in the six displayed monomials gives, together with \(t,v\), an exponent basis of determinant \(-1\). Consequently, after a fixed monomial shift, each **individual finite Laurent coefficient** is
\[
F(p,q,z,j,k,l)
\binom{\rho-p+q-j+k}{i}\binom{s+k+l}{b'},
\]
where \(i,b'\) are the two basis indices for \(t,v\), and \(\rho=r+\operatorname{mult}_{18}(N)+\operatorname{mult}_{38}(N)\). There is no sum over competing tilted peaks. In the original seed coordinates, the slopes of the two binomials’ (top, bottom) indices are respectively \((-e_3,e_1-e_8)\) and \((-e_5,e_4)\). Thus along any seed coordinate at most one index of either binomial varies, by unit steps. Each binomial is log-concave with interval support.

The remaining array \(F\) is log-concave with interval support **along every integer line**. To see this, pair two selections from each labeled factor copy and fix their intersection and union. Each connected component of their difference must go wholly to one selection or the other, and either choice is allowed independently. Every such component is an interval in the displayed order \(P,Q,R,J,K,L\); this was also checked on all 76 ordered single-factor selection pairs.

For a pair of total exponent \(2\alpha\), represent each free interval \([u,w]\) by an edge \((u,w+1)\), oriented according to which selection receives it. Every vertex has even degree because each variable has even total free coverage. The split \((\alpha,\alpha)\) counts balanced orientations; a split \((\alpha-\delta,\alpha+\delta)\) counts orientations of a prescribed imbalance. Balanced orientations are at least as numerous: writing \(E_G(b)\) for the count at imbalance \(b\), pairing orientations at \(b,-b\) by their disagreement edge set \(S\) gives
\[
E_G(b)^2-E_G(b)=\sum_{S\subsetneq E(G)}E_{G\setminus S}(0)E_S(b).
\]
Every contributing \(S\) has even degrees, so induction compares the right side with its value at \(b=0\). Summing over the fixed intersections and unions proves \(F(\alpha)^2\ge F(\alpha-\delta)F(\alpha+\delta)\).

For support, take any two attainable endpoints and fix one such pair of selections. Every integer point between their exponent vectors is attained: fractional assignments of the free intervals interpolate the endpoints, and the interval incidence matrix has consecutive ones, hence is totally unimodular, so an integral assignment exists for the same integer target. Thus there are no internal zeros. Multiplication by the two binomial factors preserves both conclusions, giving unimodality as well as log-concavity for the full finite slices in \(T\).
