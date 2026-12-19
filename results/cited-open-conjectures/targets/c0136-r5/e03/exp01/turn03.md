REPORT:

**No counterexample.** Buryak’s Gaussian formula gives the proposed upper bound for every \(g\ge2\) and prime \(p\ge5\). Combined with an independently recomputed descendant integral, it certifies **\(\nu_7(D_{21})=7\)**. Thus the conjecture cannot fail by an excess denominator exponent; a shortfall at another pair \((g,p)\) remains possible.

**Why the upper bound holds.** For \(n\ge2\), write \(d_{ij}=a_ix_j-a_jx_i\). In each permutation summand of Buryak’s \(P_n\), there are \(n-1\) factors \(\zeta(z)\), each evaluated at a form of bidegree \((1,1)\) in \((a,x)\). The denominator is a product of the \(n-1\) consecutive-edge determinants, and the prefactor is a product of \(n-2\) variables \(x_i\). Selecting terms
\[
[z^{2k_i+1}]\zeta(z)=\frac{1}{4^{k_i}(2k_i+1)!},
\qquad \sum_i k_i=h,
\]
therefore gives a component \(P_{n,h}\) of bidegree \((2h,2h+n-2)\). By Legendre’s formula, \((p-1)\nu_p((2k_i+1)!)\le2k_i\), so the total scalar denominator costs at most \(s_h=\lfloor2h/(p-1)\rfloor\) powers of \(p\).

Clearing determinants **does not increase this cost**. Every summand denominator divides, up to sign, \(C=\prod_{i<j}d_{ij}\), since a permutation path uses no edge twice. Hence \(p^{s_h}CP_{n,h}\) has coefficients in \(\mathbb Z_{(p)}\). Each \(d_{ij}\) is nonzero modulo \(p\), so their product is nonzero in the polynomial ring over \(\mathbb F_p\). By polynomiality of Buryak’s summed \(P_n\), its homogeneous component \(P_{n,h}\) is a polynomial over \(\mathbb Q\). Gauss’s lemma now gives \(p^{s_h}P_{n,h}\in\mathbb Z_{(p)}[a,x]\): multiplication by \(C\) leaves the minimum coefficient valuation unchanged.

The normalized Gaussian moment sends \(a_i^{2m}\) after substitution \(a_i\mapsto ia_i\) to \((-1)^m(2m-1)!!x_i^m\), and kills odd powers. It introduces no denominators and gives total \(x\)-degree \(3h+n-2\). Writing \(X=\sum_i x_i\), the exponential term \(X^{3\ell}/(24^\ell\ell!)\) followed by division by \(X\) gives degree \(3(h+\ell)+n-3\). Thus **\(g=h+\ell\)**, and the additional cost is only \(\nu_p(\ell!)\le\ell/(p-1)\). At fixed stable genus the quotient by \(X\) is the descendant polynomial by Buryak’s formula; \(X\) is primitive modulo \(p\), so the same Gauss argument applies. The one-point case follows directly from \(1/(24^g g!)\). This proves \(\nu_p(D_g)\le\lfloor2g/(p-1)\rfloor\).

**Exact computational certificate at \((21,7)\).** The maximum scalar denominator cost before cancellation was \(6\) for \(2\le n\le7\) and \(7\) for \(8\le n\le60\). Reaching \(7\) requires \(\ell=0\) and seven factors with \(k_i=3\), all others having \(k_i=0\). At the first possible marking count, exact rational DVV recursion gave
\[
I=\langle\tau_3^7\tau_{47}\rangle_{21}
=\frac{4418012802473031180821050067}
{120479517427809172526284573778110568202240000000}.
\]
The exponents sum to \(68=\dim\overline{\mathcal M}_{21,8}\), all are at least two, and \(7^7I\equiv1\pmod7\). This supplies the matching lower bound from the definition of \(D_{21}\), without assuming the sampled profiles were exhaustive.
