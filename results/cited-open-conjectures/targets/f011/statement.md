> **Conjecture 12.4.** If \(\varphi[t]\) is a polynomial and \(h_i^*>0\), then the trivial representation occurs with non-zero multiplicity in \(\varphi_i\).

1. “All representations will be defined over \(\mathbb C\). We often identify a representation \(\chi\) with its associated character and write \(\chi(g)\) for the evaluation of the character of \(\chi\) at \(g\in G\). If \(V\) is a \(\mathbb Z\)-module, then we write \(V_{\mathbb R}=V\otimes_{\mathbb Z}\mathbb R\) and \(V_{\mathbb C}=V\otimes_{\mathbb Z}\mathbb C\).”

2. “Let \(G\) be a finite group acting linearly on a lattice \(M'=M\oplus\mathbb Z\) of rank \(d+1\) such that the projection \(M'\to\mathbb Z\) is equivariant with respect to the trivial action of \(G\) on \(\mathbb Z\). Let \(P\subseteq M_{\mathbb R}\times 1\) be a \(G\)-invariant, \(d\)-dimensional lattice polytope. By identifying \(M\) with \(M\times 0\), we regard \(M\) as a lattice with a linear \(G\)-action \(\rho:G\to\operatorname{GL}(M)\), and consider the corresponding complex \(G\)-representation \(M_{\mathbb C}\). We often identify \(P\) with the lattice polytope \(\{u\in M_{\mathbb R}\mid u\times 1\in P\}\) in \(M_{\mathbb R}\), that is \(G\)-invariant ‘up to translation’.”

3. “Recall that for any positive integer \(m\), \(\chi_{mP}\) (respectively \(\chi^*_{mP}\)) denotes the complex permutation representation induced by the action of \(G\) on the lattice points \(mP\cap M\) (respectively \(\operatorname{Int}(mP)\cap M\)), and \(\chi_{mP}\) denotes the trivial representation when \(m=0\).”

4. “If \(R(G)\) denotes the representation ring of \(G\) and \(\rho:G\to\operatorname{GL}(M)\), then we may write
   \[
   \sum_{m\geq 0}\chi_{mP}t^m=\frac{\varphi[t]}{(1-t)\det(I-\rho t)},
   \]
   for some power series \(\varphi[t]=\varphi_{P,G}[t]=\sum_{i\geq 0}\varphi_i t^i\in R(G)[[t]]\), where, by Lemma 3.1,
   \[
   \det(I-\rho t)=1-M_{\mathbb C}t+\bigwedge\nolimits^2 M_{\mathbb C}t^2-\cdots+(-1)^d\bigwedge\nolimits^d M_{\mathbb C}t^d.
   \]”

5. “It follows from the above result that \(f_P(m)\) is a polynomial of degree \(d\), called the Ehrhart polynomial of \(P\). By a routine argument, it follows that its generating series has the form
   \[
   \sum_{m\geq 0}f_P(m)t^m=\frac{h^*(t)}{(1-t)^{d+1}},
   \]
   where \(h^*(t)=h_P^*(t)=\sum_{i=0}^d h_i^*t^i\) is a polynomial of degree at most \(d\) with integer coefficients, called the \(h^*\)-polynomial of \(P\).”

6. “If we restrict to the action of the trivial group, then \(L(m)=\chi_{mP}\) restricts to the Ehrhart polynomial of \(P\), and \(\varphi[t]\) restricts to the \(h^*\)-polynomial of \(P\).”

7. “Elements of \(R(G)\) are called virtual representations, and we let \(1\in R(G)\) denote the class of the trivial representation of \(G\).”

8. “If \(W\) is an irreducible representation and \(V\cong\bigoplus V_i\), where each \(V_i\) is irreducible, then the multiplicity of \(W\) in \(V\) is the number of irreducible representations \(V_i\) isomorphic to \(W\).”
