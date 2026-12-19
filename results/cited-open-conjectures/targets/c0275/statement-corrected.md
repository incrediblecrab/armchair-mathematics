> **Remark 1.6.** Both determinant formulas are conjectured to hold in the more general setting of affine oriented matroids, with an analogous normal crossing hypothesis for the second (see Definition 5.1). Our proofs in the setting of hyperplane arrangements use realizability through the period determinant formula.

> We also prove the determinant formula conjectured in [EM26, Conjecture 1.7]. To state our result, we write
> \[
> [n]_{q^2}=1+q^2+\cdots+q^{2n-2}=\frac{1-q^{2n}}{1-q^2}.
> \]
> **Theorem 1.4.** If \(\mathcal C\) is an essential real affine hyperplane arrangement with normal crossings, that is, if any non-empty intersection of \(s\) hyperplanes in \(\mathcal C\) has codimension \(s\), then
> \[
> \det S_q=
> \prod_{\substack{K\in Z(M_0)\\K\ne E_0}}
> \bigl[|E_0\setminus K|\bigr]_{q^2}^{\beta(M_{0,K})\mu^+((M_0^K)^*)}.
> \tag{2}
> \]

> **Corollary 7.1.** For a normal crossing affine oriented matroid, the conjectural determinant formula (1) implies (2).

**Definitions and conventions**

1. **Arrangement and ground sets (§§1.1–1.2, 2.1).**

   > Let \(\mathcal C=\{H_i\}_{i\in E_0}\) be an essential arrangement of distinct affine hyperplanes in \(\mathbb R^r\). We denote its chambers by \(\mathcal F\) and its bounded chambers by \(\mathcal B\subseteq\mathcal F\).

   > Denote by \(\widehat{\mathcal C}\) and \(\mathcal C_0\) the homogenized and central arrangements attached to \(\mathcal C\), and by \(M\) and \(M_0\) the matroids of their normal vectors. Their ground sets are \(E=E_0\sqcup\{0\}\) and \(E_0\), respectively, where \(0\) labels the hyperplane at infinity.

   > The assumption that \(\mathcal C\) is essential means that the forms \(\ell_i\) span \((\mathbb R^r)^*\). Thus \(M_0\) has rank \(r\), \(M\) has rank \(r+1\), and \(M_0\) is the contraction of \(M\) by \(0\).

2. **Affine oriented matroids, faces and bounded topes (§2.3).**

   > An oriented matroid coming from a real hyperplane arrangement is called realizable.

   > An oriented matroid \(\mathcal M\) on a finite ground set \(E\) is specified by sign vectors \(G\in\{0,+,-\}^E\), called covectors, satisfying the covector axioms [BLSWZ99]. We write \(M\) for its underlying matroid and assume that \(M\) is simple of rank \(r+1\). An affine oriented matroid \((\mathcal M,0)\) has a distinguished element \(0\in E\). A covector \(G\) is feasible if \(G(0)=+\). A tope is a covector with no zero entries, and we denote the feasible topes by \(\mathcal F\).

   > The face order and zero set are given by
   > \[
   > G\le F\iff G(i)\in\{0,F(i)\}\text{ for every }i,\qquad
   > z(G)=\{i\mid G(i)=0\}.
   > \]
   > For every nonzero covector \(G\), define
   > \[
   > \dim G=r-\operatorname{rk}_M z(G).
   > \]

   > A feasible face \(G\) is bounded if every nonzero covector \(F\le G\) is feasible. We denote the bounded feasible topes by \(\mathcal B\subseteq\mathcal F\). These correspond to the bounded chambers of the affine arrangement.

3. **Normal crossing (§5.1).**

   > **Definition 5.1.** An affine oriented matroid \((\mathcal M,0)\) is normal crossing if the zero set \(z(G)\) of every feasible covector \(G\) is independent in the underlying matroid \(M\).

4. **Face polynomial, common faces and separation (§§1.1, 2.3).**

   > For a finite polytopal complex \(F\), the \(h\)-polynomial of \(F\) is defined as
   > \[
   > h(F,t)=\sum_{\varnothing\ne G\le F}(t-1)^{\dim G},\qquad h(\varnothing,t)=0,
   > \]
   > where \(G\) runs over its nonempty faces. For a closed face \(F\), let \(F_{\rm bd}\) be its complex of bounded faces. For chambers \(P,Q\in\mathcal F\), let \(\operatorname{Sep}(P,Q)\) be the set of hyperplanes separating them and put \(d(P,Q)=|\operatorname{Sep}(P,Q)|\).

   > | Affine hyperplane arrangement | Affine oriented matroid |
   > |---|---|
   > | Nonempty common face of \(\bar P,\bar Q\) | Existence of a feasible \(G\le P,Q\) |
   > | Hyperplanes separating \(P,Q\) | \(\operatorname{Sep}(P,Q)=\{i\mid P(i)\ne Q(i)\}\) |

5. **Matrix entries and bounded block (§§1.1, 6).**

   > Consider the polynomial rings \(\mathbb Z[q]\) and \(\mathbb Z[\mathbf b]=\mathbb Z[b_i\mid i\in E_0]\) in variables \(q\) and \(b_i\) for \(i\in E_0\) respectively. As shorthand, for a subset \(J\subseteq E_0\), we write \(b_J=\prod_{i\in J}b_i\).

   > For an \(\mathcal F\times\mathcal F\)-matrix \(X\), write \(X^{\mathcal B}\) for its \(\mathcal B\times\mathcal B\)-submatrix. For hyperplane arrangements with normal crossings, the \(\mathcal B\times\mathcal B\)-matrix \(S_q:=W_q^{\mathcal B}\) is the \(q\)-intersection matrix introduced previously in [EM26].

   > Let \((\mathcal M,0)\) be an affine oriented matroid. We use the definitions
   > \[
   > V_{\mathbf b}(P,Q)=b_{\operatorname{Sep}(P,Q)},\qquad
   > W_q(P,Q)=(-q)^{d(P,Q)}h((\bar P\cap\bar Q)_{\rm bd},q^2)
   > \]
   > for all \(P,Q\in\mathcal F\), interpreting faces as in Section 2. We denote the submatrix of \(W_q\) indexed by bounded topes by \(S_q\).

6. **Flats, minors and invariants (§2.2).**

   > For a matroid \(N\), write \(\operatorname{rk}_N J\) for the rank of a subset \(J\). A flat is a subset whose rank increases whenever an element outside it is added. Let \(N^J=N|J\) and \(N_J=N/J\) denote restriction and contraction, and let \(N^*\) be the dual matroid. Write \(L(N)\) for the lattice of flats and \(Z(N)\) for its cyclic flats, namely the flats \(J\) for which \(N^J\) has no coloops.

   > For a loopless matroid \(N\) of rank \(s\), let
   > \[
   > \chi_N(t)=\sum_{F\in L(N)}\mu(\varnothing,F)t^{s-\operatorname{rk}_N F},
   > \]
   > where \(\mu\) is the Möbius function of \(L(N)\). We use \(\mu^+(N)=(-1)^s\chi_N(0)\) and, for \(s>0\), \(\beta(N)=(-1)^{s-1}\chi'_N(1)\). For a matroid with loops we put \(\chi_N=0\) and \(\mu^+(N)=\beta(N)=0\). For the empty matroid, \(\mu^+(\varnothing)=1\) and \(\beta(\varnothing)=0\).

7. **Formula (1) referenced by Corollary 7.1 (§§1.2, 2.2).**

   > An affine matroid \((M,0)\) is a matroid on a ground set \(E\) with a choice of distinguished element \(0\in E\). For such a pair, we write
   > \[
   > L=L(M),\qquad L_0=\{F\in L\mid 0\in F\}.
   > \]

   > Returning to the affine matroid \((M,0)\), recall that for a flat \(F\in L\) we set \(w_F=\beta(M^F)\beta(M_F)\).

   > **Theorem 1.3.** For any essential real affine hyperplane arrangement,
   > \[
   > \det\bigl((V_{\mathbf b}^{-1})^{\mathcal B}\bigr)=
   > \frac{\displaystyle\prod_{F\in L_0\setminus\{E\}}
   > (1-b_{E\setminus F}^{\,2})^{w_F}}
   > {\displaystyle\prod_{F\in L\setminus(L_0\cup\{\varnothing\})}
   > (1-b_F^{\,2})^{w_F}}.
   > \tag{1}
   > \]

Added by a person after reading the original: J. N. Eberhardt and C. Mautner, "An intersection matrix for affine hyperplane arrangements", Algebraic Combinatorics 9 (2026), no. 2, 499–512, doi:10.5802/alco.474. This is the published version, which the citing paper cites as [EM26]; the preprint is arXiv:2407.06008v1. It is quoted from rendered pages 499, 501 and 502 of the published version. Conjecture 1.7 of the original is stated for real arrangements under the standing assumption (page 499) "that the hyperplanes are generically translated, so that the intersection of any d hyperplanes is either empty or of codimension d", and the citing paper proves it (Theorem 1.4 above). The open statement is the original's extension to affine oriented matroids (§1.4, page 502): "We assume that M̃/g = M and that (M̃, g) is generic in the sense that for any cocircuit Y of M̃, if |z(Y)| > d, then Y(g) = 0." The extension reads: "We expect that Conjecture 1.7 also holds in this more general setting: Conjecture 1.12. The determinant of the matrix S_q(M̃) is det S_q(M̃) = ∏_{K∈F∖{I}} [|I∖K|]_{q²}^{β(M/K)μ⁺(M(K)*)}". Here M is the underlying matroid of the central oriented matroid, I is its ground set and F is its set of coloop-free flats. The citing paper calls this hypothesis normal crossing (Remark 1.6, Definition 5.1). The two agree. A cocircuit with Y(g) ≠ 0 is an affine vertex whose zero set is a hyperplane of M̃, so the original's condition says that the zero set of every such vertex is independent. Every feasible covector is a conformal composition of cocircuits, at least one of them feasible, so its zero set lies in that of a feasible vertex, which gives Definition 5.1; the converse is immediate. On the exponents: the published exponent is β(M/K) μ⁺(M(K)*), where M(K) is the restriction of M to K (page 507). With M = M_0, I = E_0 and F = Z(M_0), this is exactly the citing paper's β(M_{0,K}) μ⁺((M_0^K)^*) in formula (2), so the two forms are identical. The arXiv preprint (rendered pages 2, 3 and 5) instead writes μ⁺(K), the unsigned Möbius invariant of K itself, in Theorem 1.4 and Conjectures 1.7 and 1.12. The published proof (page 507) derives the dual form from μ⁺(M*/L) = μ⁺(M(K)*), with K = I∖L. The two values differ in general: for M(K) = U_{2,3}, μ⁺(M(K)) = 2, while μ⁺(M(K)*) = μ⁺(U_{1,3}) = 1. The preprint form is superseded, and a witness should be checked against (2) only. The original's Appendix A.2–A.3 (cited in the citing paper's §1.4) already checks Conjecture 1.12 on two non-realizable examples. They are the pseudoline arrangement on the cover of Oriented Matroids [BLSWZ99] and a generic affine lifting of an orientation of the Vámos matroid, and both satisfy it. The statement to test is formula (2) above for normal crossing affine oriented matroids. A counterexample must be such an oriented matroid that is not realizable by a real affine arrangement; a realizable one is covered by Theorem 1.4.
