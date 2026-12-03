**I know of no certified counterexample.** The three searches can be grounded in classical formulas, and the moment search admits a stronger exact filter than the one proposed. None of these observations establishes the sign for an uncomputed target.

1. **Overlapping transfers: the 36-state recurrence has no eigenvalue collision.** Macdonald’s first difference operator and the Weyl alternant suffice here (Macdonald, *Symmetric Functions and Hall Polynomials*, Chapters VI and I). At a retained exponent \(d=(d_1,d_2,d_3)\), the weight is \(\nu=(3p-d_1,\,2p+d_1-d_2,\,p+d_2-d_3,\,d_3)\). Its adjacent gaps are at least \(p-4,p-6,p-4\), respectively. Thus even at \(p=6\), every retained weight is dominant, and the four exponents \(\nu_i+k(4-i)\) are strictly decreasing. Their powers of \(q\) can sum to the seed eigenvalue only if \(\nu=\mu\). This justifies every noninitial division in the proposed recurrence. An independent route for these three-row sources is Lassalle and Schlosser’s *Inversion of the Pieri formula for Macdonald polynomials*, which expands in products of one-row Macdonald functions.

2. **Three-column targets: fix the normalization before taking the six-term difference.** Macdonald duality and skew branching (Chapter VI) give the prefactor in the proposed \(P_{\mu'}[BY;q^k,q]\) calculation explicitly:
   \[
   E_\mu=\prod_{c\in\mu}[\,\operatorname{arm}(c)+1+k\operatorname{leg}(c)\,]_q,
   \qquad [r]_q=(1-q^r)/(1-q).
   \]
   This is **not** the diagonal factor \(G_\mu\). The six alternant weights are terminal weights; branching must retain intermediate subshapes that can reach them. A positive control for both the alphabet and the transpose is the one-row source: the one-row generating function and ordinary Cauchy identity give exactly
   \[
   [s_\lambda]\frac{J_{(n)}(X;q,q^k)}{(1-q)^n}
   =[n]_q!\,s_\lambda(1,q,\ldots,q^{k-1}).
   \]

3. **Jack moments: use the lattice of possible degrees.** Both proposed size-18 sources have \(\sum_c\operatorname{arm}(c)=30\) and \(\sum_c\operatorname{leg}(c)=25\). Their reciprocity exponent is therefore \(D=98\) for \(k=2\) and \(D=141\) for \(k=3\). For \(k=2\), nonnegative coefficients require **\(M_4\ge M_2\)**, since \(x^4-x^2\ge0\) at every integer \(x=d-D/2\). For \(k=3\), they require **\(M_2\ge M_0/4\)** and **\(M_4-\tfrac52M_2+\tfrac9{16}M_0\ge0\)**: the latter sums \((x^2-\tfrac14)(x^2-\tfrac94)\) over half-integer \(x\), where it is never negative. These filters cost no additional Taylor orders. For exact recovery, the classical Frobenius character formula converts (2.1) directly to the Schur Gram matrix, with characters computable by Murnaghan–Nakayama. A failed filter would identify a target worth recovering; the requested certificate would still be a specific negative \([q^d]\) of its normalized Schur coefficient.
