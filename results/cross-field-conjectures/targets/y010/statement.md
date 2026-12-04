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
