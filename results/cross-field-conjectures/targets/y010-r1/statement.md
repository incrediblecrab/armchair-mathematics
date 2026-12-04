> We conjecture that
> \[
> T_{d;N}\simeq R_{>}\equiv
> \frac{\bigoplus_{|A|>N}\mathbb C[T_\bullet]R_A}
> {\mathrm{OLE}_{|A|>N}}\,.
> \tag{2.24}
> \]

- “For clarity of presentation, we focus here on the spaces \(H_{d;N}\) of \(U(N)\)-invariant polynomials built from \(d\) bosonic \(N\times N\) matrices \(X_i\), transforming in the adjoint representation of \(U(N)\).”

- “We denote as \(W_\alpha\) the product of any sequence of matrices (a word), e.g.
  \[
  W_{1232}\equiv X_1X_2X_3X_2\,.\tag{2.2}
  \]
  We have an obvious concatenation product \(W_\alpha W_\beta=W_{\alpha\beta}\) defining the tensor algebra of \(\mathbb C^d\). We only consider non-trivial words unless otherwise stated, i.e. whenever we sum over \(\alpha\) we do not include \(\alpha=\emptyset\).”

- “The traces \(T_\bullet\) are labeled by cyclic words and the generators \(R_\bullet\) by an unordered collection of ordered words, e.g.
  \[
  T_{[XY]}=T_{[YX]}\,,\qquad R_{(X,Y)}=R_{(Y,X)}\,.\tag{A.2}
  \]”

- “A convenient way to encode this statement is to introduce the space \(H_{d;\infty}=\mathbb C[T_\bullet]\) of polynomials in a collection of variables \(T_{[\alpha]}\) representing the traces at \(N=\infty\). We can then define a surjective map
  \[
  \pi_N:H_{d;\infty}\to H_{d;N},\qquad \pi_N\bigl(T_{[\alpha]}\bigr)=\operatorname{Tr}W_\alpha\,.\tag{2.5}
  \]
  We will refer to the kernel of this map as the space \(T_{d;N}\) of trace relations, i.e. we have
  \[
  0\to T_{d;N}\to H_{d;\infty}\to H_{d;N}\to 0\,.\tag{2.6}
  \]”

- “We will often employ a multi-index notation \(\Lambda_A\), with \(A\) denoting a symmetric collection of \(\alpha\)’s and \(|A|=n\).”

- “We will find it useful to define a \(\mathbb C[T_\bullet]\)-module \(R\) with generators \(R_A\) (including \(R_\emptyset\)) and relations
  \[
  \begin{aligned}
  R_{(\alpha,\beta_1,\cdots,\beta_n)}
  +\sum_{i=1}^{n}R_{(\beta_1,\cdots,\alpha\beta_i,\cdots,\beta_n)}
  &=T_{[\alpha]}R_{(\beta_1,\cdots,\beta_n)}\\
  R_{(\alpha,\beta_1,\cdots,\beta_n)}
  +\sum_{i=1}^{n}R_{(\beta_1,\cdots,\beta_i\alpha,\cdots,\beta_n)}
  &=T_{[\alpha]}R_{(\beta_1,\cdots,\beta_n)}
  \end{aligned}\tag{2.18}
  \]
  and a module map \(R_A\to\Lambda_A\) to \(\mathbb C[T_\bullet]\).”

- “It suffices to impose the open loop equations for one representative of each cyclic class of \(\alpha\), since the remaining equations follow from the commutator relations discussed in Section 3.3.”

- “This characterizes the space \(T_{d;N}\) of trace relations as the quotient of \(\bigoplus_{|A|>N}\mathbb C[T_\bullet]R_A\) by all linear combinations of open loop equations which involves these \(R_A\)’s only:
  \[
  T_{d;N}\simeq
  \frac{\bigoplus_{|A|>N}\mathbb C[T_\bullet]R_A}
  {\mathrm{OLE}\cap\bigoplus_{|A|>N}\mathbb C[T_\bullet]R_A}\,.\tag{2.22}
  \]”

- “We can define a simpler \(\mathbb C[T_\bullet]\)-module \(R_>\) by quotienting \(\bigoplus_{|A|>N}\mathbb C[T_\bullet]R_A\) only by the open loop equations involving \(R_A\) with \(|A|>N\).” “Here, \(\mathrm{OLE}_{|A|>N}\) denotes open loop equations involving only generators \(R_A\) with \(|A|>N\).”


Added by a person on December 4, 2026, after reading the statement on the rendered page (arXiv:2611.18539v1, PDF p. 13 (printed p. 11), Eq. (2.24), with the module R of Eq. (2.18) on PDF p. 12 and Eqs. (2.20) to (2.23) on PDF p. 13). The statement tested here is our reading of "≃" as the natural map: write F_> = ⊕_{|A|>N} ℂ[T_•]R_A; every open loop equation involving only generators R_A with |A| > N lies in OLE ∩ F_>, so the module R_> of (2.24) maps onto the right side of (2.22), and the conjecture says this map is injective, that is OLE_{|A|>N} = OLE ∩ F_> as submodules of F_>, for every number d ≥ 1 of matrices and every N ≥ 0. Here OLE is the ℂ[T_•]-submodule of the free module on the generators R_A (A an unordered collection of nonempty words; R_∅ is the empty collection) spanned by both rows of the open loop equations (2.18), for all nonempty words α and all collections (β_1, …, β_n) of nonempty words, n ≥ 0; OLE_{|A|>N} is spanned by those equations (2.18) in which every generator that appears has |A| > N (that is, n ≥ N + 1). Both sides are graded by the number of occurrences of each letter, and each graded piece is finite-dimensional. A counterexample is one d, N and multidegree, and one explicit ℚ[T_•]-linear combination of open loop equations whose result involves only generators R_A with |A| > N but which is not in OLE_{|A|>N}, with the non-membership certified by exact linear algebra over ℚ against the full span, in that multidegree, of all trace-monomial multiples of the equations of OLE_{|A|>N}.
