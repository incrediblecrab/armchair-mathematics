> **Remark 1.6.** Both determinant formulas are conjectured to hold in the more general setting of affine oriented matroids, with an analogous normal crossing hypothesis for the second (see Definition 5.1). Our proofs in the setting of hyperplane arrangements use realizability through the period determinant formula.

> The following theorem proves Lam’s determinant conjecture [Lam25, Conjecture 8.10] in the case of real affine hyperplane arrangements.
>
> **Theorem 1.3.** For any essential real affine hyperplane arrangement,
> \[
> \det\bigl((V_{\mathbf b}^{-1})^{\mathcal B}\bigr)
> =
> \frac{\displaystyle\prod_{F\in L_0\setminus\{E\}}
> (1-b_{E\setminus F}^{2})^{w_F}}
> {\displaystyle\prod_{F\in L\setminus(L_0\cup\{\varnothing\})}
> (1-b_F^{2})^{w_F}}.
> \tag{1}
> \]

**Definitions and conventions**

1. **Arrangement and chambers (§§1.1, 2.1).** “Let \(\mathcal C=\{H_i\}_{i\in E_0}\) be an essential arrangement of distinct affine hyperplanes in \(\mathbb R^r\). We denote its chambers by \(\mathcal F\) and its bounded chambers by \(\mathcal B\subseteq\mathcal F\).” “Write \(\mathcal C=\{H_i\}_{i\in E_0}\), where \(H_i=\{f_i=0\}\) and \(f_i(x)=\ell_i(x)+c_i\) for linear functionals \(\ell_i\in(\mathbb R^r)^*\) and scalars \(c_i\in\mathbb R\).” “The assumption that \(\mathcal C\) is essential means that the forms \(\ell_i\) span \((\mathbb R^r)^*\).”

2. **Ground set and flats (§§1.2, 2.2).** “Denote by \(\widehat{\mathcal C}\) and \(\mathcal C_0\) the homogenized and central arrangements attached to \(\mathcal C\), and by \(M\) and \(M_0\) the matroids of their normal vectors. Their ground sets are \(E=E_0\sqcup\{0\}\) and \(E_0\), respectively, where \(0\) labels the hyperplane at infinity.” “A flat is a subset whose rank increases whenever an element outside it is added.” “An affine matroid \((M,0)\) is a matroid on a ground set \(E\) with a choice of distinguished element \(0\in E\). For such a pair, we write
   \[
   L=L(M),\qquad L_0=\{F\in L\mid 0\in F\}.
   \]”

3. **Affine oriented matroid and bounded topes (§2.3).** “An oriented matroid \(\mathcal M\) on a finite ground set \(E\) is specified by sign vectors \(G\in\{0,+,-\}^E\), called covectors, satisfying the covector axioms [BLSWZ99]. We write \(M\) for its underlying matroid and assume that \(M\) is simple of rank \(r+1\). An affine oriented matroid \((\mathcal M,0)\) has a distinguished element \(0\in E\). A covector \(G\) is feasible if \(G(0)=+\). A tope is a covector with no zero entries, and we denote the feasible topes by \(\mathcal F\).” “The face order and zero set are given by
   \[
   G\le F\iff G(i)\in\{0,F(i)\}\text{ for every }i,\qquad z(G)=\{i\mid G(i)=0\}.
   \]”
   “A feasible face \(G\) is bounded if every nonzero covector \(F\le G\) is feasible. We denote the bounded feasible topes by \(\mathcal B\subseteq\mathcal F\). These correspond to the bounded chambers of the affine arrangement.”

4. **Separators, monomials, and Varchenko matrix (§§1.1, 2.3).** “For chambers \(P,Q\in\mathcal F\), let \(\operatorname{Sep}(P,Q)\) be the set of hyperplanes separating them and put \(d(P,Q)=|\operatorname{Sep}(P,Q)|\).” “\(\operatorname{Sep}(P,Q)=\{i\mid P(i)\ne Q(i)\}\)” “As shorthand, for a subset \(J\subseteq E_0\), we write \(b_J=\prod_{i\in J}b_i\).” “**Definition 1.1.** [Var93] The Varchenko matrix \(V_{\mathbf b}\) is the \(\mathcal F\times\mathcal F\)-matrix with \((P,Q)\)-entry
   \[
   V_{\mathbf b}(P,Q)=b_{\operatorname{Sep}(P,Q)}\in\mathbb Z[\mathbf b],
   \]
   for any pair of chambers \(P,Q\in\mathcal F\).” “For an \(\mathcal F\times\mathcal F\)-matrix \(X\), write \(X^{\mathcal B}\) for its \(\mathcal B\times\mathcal B\)-submatrix.”

5. **Exponents and beta invariant (§§1.2, 2.2).** “For any flat \(F\) of \(N\), we set
   \[
   w_F=\beta(N^F)\beta(N_F),
   \]
   where \(N^F=N|F\) denotes the restriction to \(F\) and \(N_F=N/F\) denotes the contraction by \(F\).” “For a loopless matroid \(N\) of rank \(s\), let
   \[
   \chi_N(t)=\sum_{F\in L(N)}\mu(\varnothing,F)t^{s-\operatorname{rk}_N F},
   \]
   where \(\mu\) is the Möbius function of \(L(N)\). We use \(\mu^+(N)=(-1)^s\chi_N(0)\) and, for \(s>0\), \(\beta(N)=(-1)^{s-1}\chi'_N(1)\). For a matroid with loops we put \(\chi_N=0\) and \(\mu^+(N)=\beta(N)=0\). For the empty matroid, \(\mu^+(\varnothing)=1\) and \(\beta(\varnothing)=0\).”

6. **Sign-corrected normalization (§3.1).** “We are interested in the \(\mathcal B\times\mathcal B\)-submatrix \(B_{\mathbf b}^{\mathcal B}\). This block is independent of \(b_0\). Indeed, every nonzero face of a bounded tope is feasible, so none of the zero sets in its face flags contains \(0\). Proposition 3.1 therefore gives
   \[
   B_{\mathbf b}^{\mathcal B}
   =\bigl(B_{\mathbf b}|_{b_0=0}\bigr)^{\mathcal B}
   =(-1)^r(V_{\mathbf b}^{-1})^{\mathcal B}.
   \]
   Since \(|\mathcal B|=\beta(M)\), the determinants differ by the sign
   \[
   \det B_{\mathbf b}^{\mathcal B}
   =(-1)^{r\beta(M)}\det\bigl((V_{\mathbf b}^{-1})^{\mathcal B}\bigr).
   \]”
   “**Remark 3.2.** Theorem 1.3 is stated in this Varchenko normalization. The Betti determinant in [Lam25, Conjecture 8.10] is missing this global sign, which is already visible in [Lam25, Example 8.11].”

Added by a person after reading the original: T. Lam, "Matroids and amplitudes", arXiv:2412.06705v4 (the version the citing paper cites as [Lam25]), quoted from rendered pages 30 and 32. Section 8 opens: "In this section we consider an affine oriented matroid (M, 0)." Its conjecture reads: "Conjecture 8.10. The determinant of the T^0 × T^0 matrix \overline{⟨·,·⟩}_B is equal to ∏_{F∈L_0∖1̂} (1 − b²_{E∖F})^{β(F)β(M_F)} / ∏_{F∈L∖(L_0∪0̂)} (1 − b²_F)^{β(F)β(M_F)}." By Lam's page 31, the bar means the coefficients satisfy b_E = ∏_{e∈E} b_e = 1. That does not affect (1). The bounded block does not depend on b_0 (citing paper, §3.1), and neither side of (1) involves b_0. The original therefore poses the conjecture for every affine oriented matroid, with no further hypothesis, not only for those coming from real arrangements. The display above is the citing paper's Theorem 1.3, which proves the identity for every essential real affine hyperplane arrangement, that is, for every realizable affine oriented matroid. By its Remark 3.2, Lam's printed form lacks a global sign, which is already visible in Lam's Example 8.11 (rendered pages 32–33). The statement to test is identity (1) in the sign-corrected Varchenko normalization above, for affine oriented matroids with simple underlying matroid of rank r + 1, given by their covectors. Simplicity is the citing paper's standing assumption. Lam's conjecture has no simplicity hypothesis, so a witness of this form also refutes Lam's conjecture, and a non-simple one is outside this target. A counterexample must be an affine oriented matroid that is not realizable by a real affine arrangement. A realizable one cannot refute it, and a failure of the global sign alone refutes only the printed form, which is already known.
