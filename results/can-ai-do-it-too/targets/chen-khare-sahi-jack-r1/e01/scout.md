**Conjecture 4 is false.** The first proposed counterexample works: take \(n=5\), \(\sigma=1\), \(\tau=3/2\), \(\lambda=(3,2)\), and \(\mu=(3,1,1)\). Their partial sums are \((3,5,5,5,5)\) and \((3,4,5,5,5)\), so \(\lambda\succcurlyeq\mu\). The exact separating value is **\(1/4522>0\)**, whereas every product eligible to occur in a semiring representation has value at most zero.

**Why the certificate separates.** Write \(Q_\nu^\tau=P_\nu(x;\tau)/P_\nu(\mathbf1;\tau)\) and \(F_\tau=Q_{32}^\tau-Q_{311}^\tau\). Suppose \(F_\tau\) had a representation in the Schur semiring. By homogeneity, retain only degree-five products. Since \(F_\tau(\mathbf1)=0\), every retained product with positive coefficient must contain a difference: products without one evaluate to \(1\), and those with one evaluate to \(0\).

In fact, each nonzero retained product contains **exactly one** difference. In lexicographic monomial order, a nonzero Schur difference \(Q_\rho^1-Q_\eta^1\) has leading exponent \(\rho\) and positive leading coefficient. Moreover, \(\rho_1\ge2\), since a column is minimal in dominance at its degree. Leading exponents add under multiplication, so two differences give a leading first exponent at least \(4\). Such a product cannot occur: all products have positive leading coefficients, so the largest leading monomial in the sum survives, while \(F_\tau\) has leading exponent \((3,2,0,0,0)\) by Jack triangularity.

Now take the ring homomorphism \(\phi(e_j)=1\) for \(1\le j\le5\). Through degree five this is the classical involution \(\omega\) followed by evaluation at the one-letter alphabet \((1)\). Thus \(\phi(s_\nu)=s_{\nu'}(1)\), which is \(1\) for columns and \(0\) otherwise. Every normalized Schur therefore has nonnegative value, and every nonzero Schur dominance difference has nonpositive value because its upper partition is not a column. With exactly one difference per product, this forces \(\phi(F_\tau)\le0\).

**Exact Jack evaluation.** Through degree five, \(\phi(p_r)=(-1)^{r-1}\). Hence on a homogeneous symmetric function of degree \(d\), \(\phi\) is \((-1)^d\) times evaluation at virtual rank \(-1\): specialize \(p_r=N\) and then set \(N=-1\). The classical Jack evaluation formula, in the paper’s convention \(\alpha=1/\tau\), consequently gives
\[
\phi(Q_\nu^\tau)=
\prod_{(i,j)\in\nu}\frac{\tau-c_{ij}}{5\tau+c_{ij}},
\qquad c_{ij}=j-1-\tau(i-1).
\]
The two shapes share four boxes; their remaining boxes have contents \(1-\tau\) for \((3,2)\) and \(-2\tau\) for \((3,1,1)\). Subtracting gives
\[
\phi(F_\tau)=
\frac{(\tau-1)(2-\tau)(\tau+1)}
     {5(4\tau+1)(5\tau+1)(5\tau+2)}.
\]
Thus the same certificate works for **every \(1<\tau<2\)**. At \(\tau=3/2\), the individual values are \(-1/11305\) and \(-1/3230\), giving the claimed positive difference.

**Literature leads.** The classical ingredients above are in I. G. Macdonald, *Symmetric Functions and Hall Polynomials* (2nd ed., 1995), and R. P. Stanley, “Some combinatorial properties of Jack symmetric functions” (1989). I am citing these for the identities, not for the counterexample. For the other two hypotheses:

- **Rank-four plateau:** The classical Pieri rule makes the endpoint certificate explicit: \(E_2E_1-E_3=\tfrac56(Q_{21}^1-Q_{111}^1)\) in four variables. This proves endpoint membership, not that the endpoint lies on a proper face. Farkas duality applied to the finite degree-\(3r\) product cone is the appropriate test for the proposed supporting functional.
- **Rank-three specialization:** Newton’s identities and Jacobi–Trudi suffice; no cubic roots need be computed. A useful shortcut for normalized monomials is to average \(x_i^a x_j^b x_k^c\) over the six ordered triples of distinct indices, using inclusion–exclusion to express that average in power sums. This works unchanged for repeated or zero parts. A negative discriminant only selects search points; the generator inequalities, not the discriminant, certify separation.
