**No certified counterexample from memory.** The strongest reduction I can justify is that, for all three proposed targets of \(\lambda=(4,3,1)\), the large-\(k\) boundary polynomials have degree **at most three**, rather than seven. The following tests use classical results from Macdonald’s *Symmetric Functions and Hall Polynomials* and the Jing–Józefiak two-row formula.

1. **Large \(k\): cancel before extracting coefficients.** Write \(F=c_\lambda[P_\mu(t)]P_\lambda(q,t)\), where \(c_\lambda=\prod_{x\in\lambda}(1-q^{a(x)}t^{\ell(x)+1})\) and brackets denote a basis coefficient. With \(q\) indeterminate, the three row-end boxes give three factors of \(1-t\). There is a fourth: at \(t=1\), both Macdonald and Hall–Littlewood \(P\) specialize to the monomial basis, so the transition coefficient is regular and vanishes for \(\mu\ne\lambda\). Thus \(G=F/(1-t)^4\in\mathbb Z[q,t]\) for each proposed target. Writing \(G=\sum g_{ij}q^it^j\), the exact normalized coefficient is
   \[
   \sum_{ik+j\le d}g_{ij}\binom{d-ik-j+3}{3}.
   \]
   At \(d=ak+h\) with \(h\) fixed, this is at most cubic in \(k\) once the summation set stabilizes. Root isolation therefore suffices for each proposed boundary test. It does **not** by itself rule out negative coefficients in the gaps between boundaries.

2. **Balanced three-row targets: use the two-row source for an independent calculation.** Jing–Józefiak express a two-row Macdonald polynomial in products \(g_a g_b\), where \(g_a=Q_{(a)}(q,t)\) is the one-row Macdonald \(Q\)-function. For each product, the Hall–Littlewood Cauchy identity gives the exact entry
   \[
   [P_\mu(t)]\,g_a g_b
   =[u^av^b]\,Q_\mu\!\left[\frac{u+v}{1-q};t\right].
   \]
   Here the right side is the **ordinary Hall–Littlewood \(Q\)**, not \(Q'\), and the alphabet is plethystic. Applying the two-row formula with the integral-form scalar gives a check for every proposed \(m,\epsilon,k\) that does not use the signed three-variable kernel or its expansion convention.

3. **Near-column targets: invert vertical Pieri in a block of size at most four.** Put \(\mu_s=(2^s,1^{n-2s})\). Hall–Littlewood vertical Pieri gives
   \[
   e_{n-j}e_j=\sum_{s=0}^j {n-2s\brack j-s}_t P_{\mu_s}(t)
   \qquad(0\le j\le n/2).
   \]
   Thus, with \(A_j=[z^j]J_{\lambda'}(t,q)[(1+z)/(1-q)]\) as proposed, compute \(H_0=A_0\) and \(H_j=A_j-\sum_{s<j}{n-2s\brack j-s}_tH_s\). The normalized entry is exactly \(b_{\mu_j}(t)H_j/(1-t)^n\), with \(b_\mu(t)=\prod_i(t;t)_{m_i(\mu)}\), evaluated at \(q=t^k\). Macdonald principal specialization gives \(A_0=q^{n(\lambda')}\), recovering the column control \([n]_t!\,t^{k n(\lambda')}\). For \(r=2,3\), only the sign **after** Pieri subtraction and normalization bears on the conjecture.
