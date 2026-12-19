The proposed \(k=3\) starter **does not vanish at \(q=1\)**. For \(\mu=(11,6,4)\) and \(\lambda=(5,4,3,3,2,2,1,1)\), I get
\[
F_{\mu,\lambda}^{(3)}(1)
=\frac{160767}{49}\prod_{c\in\mu}\bigl(\operatorname{arm}(c)+1+3\operatorname{leg}(c)\bigr)>0,
\]
where \(F_{\mu,\lambda}^{(k)}=[s_\lambda]J_\mu(x;q,q^k)/(1-q)^{|\mu|}\). This rules out the proposed zero/nonzero test for that pair, **not** a negative coefficient in another degree. I do not have a counterexample or a proof of the conjecture.

**1. Zero-at-one search: Jack projection and Jacobi–Trudi.** The classical sources I would use are Macdonald’s *Symmetric Functions and Hall Polynomials* and Stanley’s *Some combinatorial properties of Jack symmetric functions*. Macdonald’s norm formula and the power-sum scalar product give
\[
F_{\mu,\lambda}^{(k)}(q)=
\prod_{c\in\mu}[\operatorname{arm}(c)+1+k\operatorname{leg}(c)]_q
\;[P_\mu]\,s_\lambda[(1+q+\cdots+q^{k-1})X],
\qquad [r]_q=\frac{1-q^r}{1-q}.
\]
The cell factor here is the **dual** one: the norm of \(P_\mu\) converts the factor in (1.1) to this product. Three variables suffice when \(\ell(\mu)=3\).

Here is the arithmetic for the starter. Put \(f=s_\lambda[X+X+X]\) and let \(L\) extract the monic Jack coefficient indexed by \(\mu\) at parameter \(1/3\). Only the interval from \(\mu\) to \((12,7,2)\) contributes:
   
| \(\nu\) | \([m_\nu]f\) | \(L(m_\nu)\) |
|---|---:|---:|
| \((12,7,2)\) | 72 | \(305/147\) |
| \((12,6,3)\) | 648 | \(15/7\) |
| \((12,5,4)\) | 1440 | \(-7/3\) |
| \((11,8,2)\) | 378 | \(9/7\) |
| \((11,7,3)\) | 4050 | \(-2\) |
| \((11,6,4)\) | 12717 | \(1\) |

The middle column is reproducible by Jacobi–Trudi with \(\sum h_r z^r=\prod_{i=1}^3(1-x_i z)^{-3}\). For the last column, use \(L(m_\mu)=1\) and \(L(Dg)=320L(g)\), where the Jack operator in this normalization is
\[
D=\sum_i x_i^2\partial_i^2+
6\sum_{i\ne j}\frac{x_i^2}{x_i-x_j}\partial_i.
\]
The dot product is \(160767/49\). The same small-interval computation applies to the other triples; only an actual zero needs the second evaluation.

**2. Four-row plateau: group the Weyl alternant before computing coefficients.** There is an explicit shortlist of terms that can compensate the tripled subtraction. Write \(M_v\) for the normalized monomial coefficient indexed by the decreasing rearrangement of \((2h,h+v_1,h+v_2,h+v_3,h+v_4,2)\). The subtotal from permutations fixing the two end positions is exactly
\[
M_0-3M_{(1,0,0,-1)}
+M_{(1,1,-1,-1)}
+2M_{(2,0,-1,-1)}
+2M_{(1,1,0,-2)}
-2M_{(2,0,0,-2)}.
\]
Indeed, the plateau shifts are the displacements \(w(i)-i\) of an \(S_4\) permutation. The two positive terms of multiplicity two come from the two orientations of consecutive three-cycles; the positive term of multiplicity one comes from two disjoint adjacent swaps. All unlisted displacement types exceed a dominance bound. This is a subtotal, not a sign certificate: in the full \(S_6\) alternant, endpoint-moving permutations can survive, though the first and fifth prefix bounds force \(w(1)\le2\) and \(w(6)\ge5\).

**3. Mirror family: reuse one three-variable constant-term kernel.** Orthogonalizing \(m_{21}=p_2p_1-p_3\) against \(e_3\) by (2.1) gives
\[
P_{(2,1)}(X;q,q^2)=m_{21}+
\left(2+\frac{q+q^3}{[5]_q}\right)e_3.
\]
Thus, with \(d=x_1x_2x_3\), the proposed \(Q\) is
\[
Q=d^m\left(\sum_{i\ne j}x_i/x_j+2+\frac{q+q^3}{[5]_q}\right).
\]
In Macdonald’s finite-variable constant-term scalar product, the entire denominator \(\mathrm{CT}(Q(X)Q(X^{-1})\Delta)\) is therefore **independent of \(m,a,b\)**. For the varying numerator, classical skew-Schur branching on the three alphabets \((x_i,qx_i)\) computes the required weights using only \(s_{\rho/\sigma}(1,q)\). This separates the reusable signed kernel from the tableau counts without treating a negative numerator coefficient as a counterexample.
