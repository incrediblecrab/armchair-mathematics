> Let us compare these observations with [23, Conjecture 12.2], which says that if \(\varphi[t]\) is effective then its evaluation at 1, called the equivariant volume, is a permutation representation.

- **Representation ring and characters (§2.1):** “We write \(R(G)\) for the representation ring of \(G\), whose elements are formal \(\mathbb Z\)-linear combination of representations, where addition is given by direct sums and multiplication by tensor products. By an abuse of notation, we identify a representation \(\rho:G\to\mathrm{GL}_{n+1}(\mathbb C)\) with its class \([\rho]\in R(G)\) and also with its character \(\chi:=(g\mapsto\operatorname{tr}\rho(g))\).”
- **Effective class (§2.1):** “An element of \(R(G)\) is effective if it is the class of a genuine representation, that is, a nonnegative combination of irreducible characters.”
- **Equivariant Ehrhart series (§2.1):** “For \(k\geq 0\), let \(\chi(k)\in R(G)\) be the class of the permutation representation of \(G\) acting on the lattice points \(kP\cap M_k\), where \(0P\cap M_0=\{0\}\). The equivariant Ehrhart series is
  \[
  \mathrm{EES}_P^G(t)=\sum_{k\geq 0}\chi(k)t^k
  =\frac{\varphi[t]}{\det(I-t\rho)}
  =\varphi[t]\sum_{k\geq 0}\mathrm{Sym}^k(\rho)\,t^k,
  \]
  where \(\rho:G\to\mathrm{GL}_{n+1}(\mathbb Z)\) is the natural representation as above and the denominator is the formal alternating sum of alternating representations \(\det(I-t\rho)=\sum_i(-1)^i[\bigwedge^i\rho]\,t^i\).”
- **Equivariant \(H^*\)-series and effectiveness (§2.1):** “The power series \(\varphi[t]\in R(G)[[t]]\) is the equivariant \(H^*\)-series. We call \(\varphi[t]\) polynomial if it lies in \(R(G)[t]\) and we say \(\varphi[t]\) is effective if each of its coefficients is effective.”
- **Coefficient conventions (§2.1; Proposition 2.5):** “If \(g=e\) is the identity, then we recover the usual \(h^*\)-polynomial \(\varphi[t](e)=h_P^*(t)\).” “For a polynomial \(f\) we write \([f(t)]_i\) for the coefficient of \(t^i\) in \(f\), and we also write \((h_P^*)_i=[h_P^*(t)]_i\).” “\(\varphi_i\) is the coefficient of \(t^i\) in \(\varphi[t]\).”
- **Order-two convention and permutation representations (§2.2; Remark 8.9):** “From now on the group \(G=\langle\sigma\rangle\) has order two.” “In our setting of a group of order two, the \(i\)th coefficient is a permutation representation if and only if \(0\leq\varphi_i(\sigma)\leq(h_P^*)_i\).”
