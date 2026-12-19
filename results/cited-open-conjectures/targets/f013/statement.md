> **Conjecture 1.5 ([22, Conjecture 12.4]).** Let \(P\) be a \(G\)-invariant polytope. Assume \(H^*(P;G)[t]\) is an effective polynomial. If the coefficient of \(t^m\) in \(h^*_P(t)\) is positive, then the coefficient of \(t^m\) in \(H^*(P;G)[t]\) contains the trivial representation with non-zero multiplicity.

- “The Ehrhart function \(i_P:\mathbb{Z}_{\geq 0}\to\mathbb{Z}_{\geq 0}\) of a polytope \(P\subseteq\mathbb{R}^n\) counts the number of lattice points \(i_P(d)=|dP\cap\mathbb{Z}^n|\) in its \(d\)-th dilation, for \(d\geq 1\). By convention, we take \(i_P(0)=1\).”

- “If \(P\) is an \(n\)-dimensional lattice polytope, then the Ehrhart series takes the form
  \[
  \mathrm{ES}_P[t]=\sum_{d\geq 0}i_P(d)t^d=\frac{h^*_P(t)}{(1-t)^{n+1}}
  \]
  for some polynomial \(h^*_P(t)\in\mathbb{Z}[t]\) of degree \(\leq d\) called the \(h^*\)-polynomial of \(P\).”

- “Group actions are left actions and group representations are over the complex numbers \(\mathbb{C}\). Given a group \(G\), its representation ring \(R(G)\) is the ring of formal differences of isomorphism classes of representations of \(G\). Addition in \(R(G)\) is given by direct sums and multiplication by tensor products. Since we work with finite groups and representations over \(\mathbb{C}\), by a slight abuse of notation, we identify representations with their characters.”

- “Assume the group setup with \(G\leq\mathrm{GL}_{n+1}(\mathbb{Z})\) a finite group. Since \(\mathrm{GL}_{n+1}(\mathbb{Z})\subseteq\mathrm{GL}_{n+1}(\mathbb{C})\) there is a natural \((n+1)\)-dimensional representation of \(G\) given by the inclusion map \(\rho:\mathrm{GL}_{n+1}(\mathbb{Z})\to\mathrm{GL}_{n+1}(\mathbb{C})\). Let \(P\subseteq\mathbb{R}^n\) be a polytope. We say that \(P\) is \(G\)-invariant if for every \(g\in G\) we have \(g(P)=P\).”

- “Suppose \(P\) is \(G\)-invariant. The group \(G\) acts by permutation on the lattice points of \(P\) and the lattice points of each of its dilates \(mP\subseteq mM_{\mathbb{R}}\subseteq\mathbb{R}^{n+1}\) for \(m\in\mathbb{Z}_{\geq 0}\). For each \(m\in\mathbb{Z}_{\geq 0}\), denote by \(\chi_m\) the character of this permutation representation. By convention, we define \(\chi_0\) to be the trivial character. The equivariant Ehrhart series \(\mathrm{EES}_P\) and equivariant \(H^*\)-series \(H^*(P;G)\) are elements of \(R(G)[[t]]\) the power series ring with coefficients in \(R(G)\) defined by
  \[
  \mathrm{EES}_P[t]=\sum_{m\geq 0}\chi_m t^m=\frac{H^*(P;G)[t]}{\det(I_{n+1}-t\rho)}
  \]
  where \(I_{n+1}\) is the identity matrix of size \(n+1\). The function \(1/\det(I_{n+1}-t\rho)\) is the class function of \(G\) whose evaluation at \(g\in G\) is \(1/\det(I_{n+1}-t\rho(g))\).”

- “We often write \(H^*\) for \(H^*(P;G)\) if \(P\) and \(G\) are clear from context and we write \(H_m^*\) for the coefficient of \(t^m\) in \(H^*\).” “If the coefficients of \(H^*(P;G)\) are eventually zero, then we call it the equivariant \(H^*\)-polynomial of \(P\) with respect to the action of \(G\).”

- “**Definition 2.5.** Fix a group \(G\) and a \(G\)-invariant polytope \(P\). An element of \(R(G)\) is effective if it is a representation, or in other words, it can be expressed as a non-negative integer sum of irreducible representations. We say that the \(H^*\)-series \(H^*=\sum_{m\geq 0}H_m^*t^m\) is effective if \(H_m^*\) is a effective for each \(m\geq 0\).”
