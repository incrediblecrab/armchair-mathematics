> **Conjecture 12.3.** For any \(g\) in \(G\),
> \[
> \varphi[1](g)=
> \frac{\dim(P_g)!\operatorname{vol}(P_g)\det(I-\rho(g))_{(M^g)^\perp}}
> {\operatorname{ind}(P_g)}
> \]
> is a non-negative integer.

- **Notation and conventions.** “All representations will be defined over \(\mathbb C\). We often identify a representation \(\chi\) with its associated character and write \(\chi(g)\) for the evaluation of the character of \(\chi\) at \(g\in G\). If \(V\) is a \(\mathbb Z\)-module, then we write \(V_{\mathbb R}=V\otimes_{\mathbb Z}\mathbb R\) and \(V_{\mathbb C}=V\otimes_{\mathbb Z}\mathbb C\).”
- **\(G\), \(P\), and \(\rho\) (§4).** “Let \(G\) be a finite group acting linearly on a lattice \(M'=M\oplus\mathbb Z\) of rank \(d+1\) such that the projection \(M'\to\mathbb Z\) is equivariant with respect to the trivial action of \(G\) on \(\mathbb Z\). Let \(P\subseteq M_{\mathbb R}\times 1\) be a \(G\)-invariant, \(d\)-dimensional lattice polytope.” “By identifying \(M\) with \(M\times 0\), we regard \(M\) as a lattice with a linear \(G\)-action \(\rho:G\to\operatorname{GL}(M)\), and consider the corresponding complex \(G\)-representation \(M_{\mathbb C}\). We often identify \(P\) with the lattice polytope \(\{u\in M_{\mathbb R}\mid u\times 1\in P\}\) in \(M_{\mathbb R}\), that is \(G\)-invariant ‘up to translation’.”
- **\(P_g\) (Definition 5.1).** “For any \(g\in G\), let \(P_g=\{u\in P\mid g\cdot u=u\}\subseteq M_{\mathbb R}\).”
- **\(M^g\) and \((M^g)^\perp\) (§6).** “Recall that \(M^g\) denotes the subspace of \(M_{\mathbb R}\) fixed by \(g\), and let \((M^g)^\perp\) denote the orthogonal subspace in \(M_{\mathbb R}\).”
- **Volume (§2).** “Here \(\operatorname{vol}(Q)\) equals the Euclidean volume of \(Q\subseteq\operatorname{aff}(Q)\) with respect to the lattice \(\operatorname{aff}(Q)\cap M\), where \(\operatorname{aff}(Q)\) denotes the affine span of \(Q\).”
- **Index (§2).** “The index \(\operatorname{ind}(Q)\) of \(Q\) is the smallest positive integer \(m\) such that the affine span of \(mQ\) contains a lattice point.”
- **\(\chi_{mP}\) (§5).** “Recall that for any positive integer \(m\), \(\chi_{mP}\) (respectively \(\chi^*_{mP}\)) denotes the complex permutation representation induced by the action of \(G\) on the lattice points \(mP\cap M\) (respectively \(\operatorname{Int}(mP)\cap M\)), and \(\chi_{mP}\) denotes the trivial representation when \(m=0\).”
- **\(\varphi[t]\) (§6).** “If \(R(G)\) denotes the representation ring of \(G\) and \(\rho:G\to\operatorname{GL}(M)\), then we may write
  \[
  \sum_{m\geq 0}\chi_{mP}t^m=\frac{\varphi[t]}{(1-t)\det(I-\rho t)}
  \]
  for some power series \(\varphi[t]=\varphi_{P,G}[t]=\sum_{i\geq 0}\varphi_i t^i\in R(G)[[t]]\), where, by Lemma 3.1,
  \[
  \det(I-\rho t)=1-M_{\mathbb C}t+\bigwedge^2 M_{\mathbb C}t^2-\cdots+(-1)^d\bigwedge^d M_{\mathbb C}t^d.
  \]”
- **\(\varphi[1]\) (§6).** “For any \(g\) in \(G\), \(\varphi[t](g)\) is a rational function in \(t\) that is regular at \(t=1\).” “It follows from the lemma above that we may consider the rational class function \(\varphi[1]\).”
