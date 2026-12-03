**I have no certified counterexample.** From memory, the most useful classical tools here are Macdonald’s triangular difference operator and the Frobenius character formula. They substantially reduce the first two searches and give an independent check on the third.

1. **The nine-partition family at \(k=2\): project onto \(P_\mu\) without computing branching coefficients.** Macdonald’s first difference operator \(D_3\) is dominance-triangular and has eigenvalue \(E_\nu=\sum_{i=1}^3 q^{\nu_i+2(3-i)}\) on \(P_\nu\) at \(t=q^2\). These eigenvalues are distinct: the three exponents are strictly decreasing and recover \(\nu\). Thus, for the proposed six-letter Schur specialization \(S\), the exact quantity needed is
   \[
   b=[m_\mu]\left(\prod_{\mu<\nu\le B}
        \frac{D_3-E_\nu}{E_\mu-E_\nu}\right)S.
   \]
   There are only eight factors. Terms not dominating \(\mu\) can be discarded after each application by triangularity. An exact input check for **all three** proposed \(m\) is \([m_B]S=q^{6m}\): attaining both maximal prefix sums forces each successive pair of equal-length rows to be filled with its corresponding pair of letters. The second row of each pair supplies a \(q\), for a total exponent \((3m+1)+2m+(m-1)=6m\). This checks the top term, not the sign at \(\mu\).

2. **The large-\(k\) pairs: recover the entire bivariate numerator from one exact specialization per pair.** Using the stated bound \(A\) on \(\deg_q B(q,t)\), take \(K=A+1\), namely **11** for \(((4,3,2),(3,3,2,1))\) and **15** for \(((5,3,2),(3,3,3,1))\). Then
   \[
   b_{ij}=[q^{Kj+i}]B(q,q^K),\qquad 0\le i<K.
   \]
   No two exponent pairs collide. Compute the **unnormalized** \(J_\mu\) in four variables by Macdonald’s triangular eigenvalue recurrence and extract its Schur coefficient by the alternant. This gives an independent route to the signed filling calculation, without enumerating fillings or extrapolating in \(k\). An exact sign check before root isolation is
   \[
   b_{A-i,L-j}=(-1)^{|\mu|}b_{ij},\qquad L=\sum_{c\in\mu}(\operatorname{leg}(c)+1).
   \]
   Indeed, inverting \(q,t\) scales (2.1) by the same factor on the whole homogeneous component, so it leaves monic \(P_\mu\) unchanged; (1.1) then gives the displayed reversal. A Sturm-sequence test on the resulting polynomials in \(k\) decides the specified offsets, not the gaps between them.

3. **The moment families: halve the series calculation and check its constant term against Jack theory.** Use the Frobenius character formula to form the Schur Gram matrix from (2.1), with character values obtained by Murnaghan–Nakayama. For each part \(r\), the scalar-product factor is
   \[
   e^{-(k-1)ru/2}\frac{\sinh(ru/2)}{\sinh(kru/2)}.
   \]
   The exponential factors multiply to the **same scalar for every partition of \(n\)**, so they can be dropped before orthogonalization. The remaining matrix is even: rational arithmetic in \(v=u^2\) modulo \(v^3\) suffices. At \(v=0\) the power-sum norms must be \(z_\rho k^{-\ell(\rho)}\), the Jack scalar product with parameter **\(1/k\)**, not \(k\). After multiplying by the centered hook factors, the coefficients of \(1,v,v^2\) are respectively \(M_0,M_2/2!,M_4/4!\). A strictly negative \(M_0M_4-M_2^2\) would therefore be an exact obstruction; a nonnegative value would not settle positivity.

The references I’m confident about are Macdonald’s *Symmetric Functions and Hall Polynomials*, second edition, for the difference operators, scalar products and character formulas, and Haglund–Haiman–Loehr’s *A combinatorial formula for Macdonald polynomials* for the filling approach. I do not know a pre-paper result deciding the signs for these specific families.
