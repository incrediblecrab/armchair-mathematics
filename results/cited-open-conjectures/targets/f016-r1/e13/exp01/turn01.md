REPORT:

**The free-action hypothesis holds in every degree.** In Example 3.11, if \(H\) acts freely on the \(d\) coordinates, then \(h^*_N(P,\rho;t)\) is effective for every \(\exp(H)\mid N\). This rules out every regular action and every disjoint union of regular orbits as a counterexample. It does not settle nonfree actions or the triangulation question.

**Exact character calculation.** Write \(E=\exp(H)\), \(h=|H|\), and \(\mathcal H_N(q)=h^*_N(P,\rho;q^N)\). An element \(g\) of order \(\ell\) has \(d/\ell\) cycles of length \(\ell\). A fixed height-\(m\) lattice point has constant coordinates on each cycle and \(m+1\) choices for the interval coordinate. Thus
\[
F_g(m)=
\begin{cases}
(m+1)\binom{m/\ell+d/\ell-1}{d/\ell-1},&\ell\mid m,\\
0,&\ell\nmid m,
\end{cases}
\qquad D_g(z)=(1-z)(1-z^\ell)^{d/\ell}.
\]
Multiplying the fixed-point series by \(D_g(q^E)\) gives \(\mathcal H_E(g)=A_g(q)B_g(q)\), where
\[
A_g=(1+q^\ell+\cdots+q^{(E-1)\ell})^{d/\ell},\qquad
B_g=1+\sum_{j=1}^{E-1}d\,\mathbf1_{\ell\mid j}q^j+(d-1)q^E.
\]
Here \(A\) is the permutation module on digit colorings \(X\to\{0,\ldots,E-1\}\), graded by digit sum. The coefficients \(B_j\) are virtual characters since \(A(0)=1\) and \(B=\mathcal H_E/A\).

**Nonconstant histograms.** Let \(C_n(g)\) count fixed colorings of histogram \(n\). For \(g\ne1\), this vanishes unless \(\ell\mid n_i\) for every \(i\). Otherwise
\[
\frac{C_n(1)}{C_n(g)}
=\frac{d!/\prod_i n_i!}{(d/\ell)!/\prod_i(n_i/\ell)!}
\ \ge\ \binom{d-1}{\ell-1}\ \ge\ d-1.
\]
To see the sharp first bound, retain one nonempty color and merge the others: the ratio cannot increase, since fixed refinements are a subset of all refinements. Write \(d=\ell r\) and the retained count as \(\ell s\), with \(1\le s<r\). The binary ratio \(R(s)=\binom{\ell r}{\ell s}/\binom rs\) is symmetric, and
\[
\frac{R(s+1)}{R(s)}
=\prod_{i=1}^{\ell-1}\frac{\ell(r-s-1)+i}{\ell s+i}\ge1
\quad\text{for }2s\le r-1.
\]
Its minimum is therefore \(R(1)=\binom{d-1}{\ell-1}\). The second bound uses \(2\le\ell\le d/2\).

For \(0<j<E\), \(B_j(1)=d\) and \(0\le B_j(g)\le d\). Since freeness gives \(h\le d\), the identity trace of \(C_nB_j\) dominates the sum of all nonidentity traces. By \(|\chi(g)|\le\chi(1)\), every irreducible multiplicity is nonnegative. The endpoint terms \(B_0=1\) and \(B_E=(d-1)\mathbf1\) are already effective.

**Constant histograms.** Only a constant digit \(a\) paired with \(2\le j\le E-2\) needs compensation: \(B_1=B_{E-1}=\mathbb C[X]\) when \(E\ge2\). Its degree is \(ad+j\), and since \(E\le h\le d\), at most one such pair occurs per degree. Change one digit from \(a\) to \(a+j-1\) and use bracket degree \(1\) if that digit is below \(E\); otherwise change it to \(a+j-(E-1)\) and use bracket degree \(E-1\). In both cases the new digit is valid and different from \(a\), and the total degree is unchanged.

Choosing the exceptional coordinate gives the histogram module \(\mathbb C[X]\). Its bracket product is therefore \(\mathbb C[X]^{\otimes2}=(d^2/h)\mathbb C[H]\). It supplies \((d^2/h)\chi(1)\) copies of each irreducible \(\chi\), whereas \(|\langle B_j,\chi\rangle|\le d\chi(1)\). This absorbs the entire suspect term, with no summand used twice. For \(E\le3\) there are no suspect terms.

Finally, for \(N=uE\), the multiplier from \(\mathcal H_E\) to \(\mathcal H_N\) is \(D_g(q^{uE})/D_g(q^E)\). Since \(\widetilde M_{\mathbb C}=\mathbb C[X]\oplus\mathbf1\), this is the graded permutation character on \(\{0,\ldots,u-1\}^{X\sqcup\{*\}}\), with degree \(E\) times digit sum. Thus effectiveness persists at every eligible \(N\).

**Numerical certificate of the compensation.** Take the dihedral group of order eight, \(X=H\sqcup H\) with left translation, and \(N=4\). The character trivial on rotations and negative on reflections has multiplicity \(-4\) in \(B_2\) alone. In the full product, the traces at elements of orders \(1,2,4\) are respectively \((408,24,0)\) at \(q^2\) and \((2312,136,0)\) at \(q^{50}\). The character sums to \(-3\) on the five involutions, so its actual multiplicities are **\(42\)** and **\(238\)**. These degrees exercise the two different digit replacements.
