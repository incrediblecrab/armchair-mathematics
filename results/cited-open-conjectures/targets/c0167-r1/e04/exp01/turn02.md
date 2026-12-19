REPORT:

**The hypothesis proves Conjecture 1: every connected simple graph on \(n\ge2\) vertices satisfies \(R\ge\lambda_2+1\).** Exact characteristic-polynomial root isolation also verified both proposed bounds on all 989 connected noncomplete graphs through seven vertices. Among them, \(P_3\) alone attained \(S_-=\chi\), and it uniquely minimized \(S_--\rho\), at \(2-\sqrt2\).

**Negative-energy lemma.** Write \(S_\pm\) for the sums of squares of the positive and negative adjacency eigenvalues, respectively. Negative energies of compressions to mutually orthogonal subspaces sum to at most \(S_-(G)\): for \(f(x)=\min(x,0)^2\), convexity gives \(f(u^\top Au)\le u^\top f(A)u\) on each unit compression eigenvector. This applies in particular to disjoint induced subgraphs, regardless of the edges between them.

Let \(H\) be connected and noncomplete, \(k=\chi(H)\), and \(\rho=\lambda_1(H)\). Ando–Lin gives \(S_+\le(k-1)S_-\), hence \(S_-\ge 2e(H)/k\) and \(S_-\ge\rho^2/(k-1)\). To prove \(S_-\ge k\), there are two cases:

- **No \(K_k\).** A vertex-critical induced \(k\)-chromatic subgraph has minimum degree at least \(k-1\) and at least \(k+2\) vertices. Indeed, on \(k\) vertices it would be complete; on \(k+1\) its complement would be a matching. At most one missing edge leaves a \(K_k\), while two disjoint missing edges permit a \((k-1)\)-coloring. Thus \(S_-\ge(k+2)(k-1)/k=k+(k-2)/k\).
- **Contains \(K_k\).** By connectedness there is an outside vertex with \(1\le s<k\) neighbors in the clique. Compress to the clique contrasts (coordinates summing to zero) and the outside vertex. The projected neighbor indicator has squared norm \(c=s(k-s)/k\). The compression has \(k-2\) eigenvalues \(-1\) and two roots of \(x^2+x-c\). For \(k\ge3\), \(c\ge(k-1)/k\ge2/3>2-\sqrt2\), so the negative root is below \(-\sqrt2\). Its square and the \(k-2\) unit contributions give \(S_->k\). For \(k=2\), the clique and its outside neighbor induce \(P_3\), contributing exactly \(2\).

Since \(\rho^2/(k-1)\ge2\rho-k+1\), averaging this last lower bound with \(S_-\ge k\) gives **\(S_-(H)\ge\rho+\tfrac12\)**.

**From the lemma to \(R\).** Put \(t=\lambda_2(G)\) and \(L=\lambda_1(G)\). If \(t\le0\), the paper’s \(R\ge\sqrt{n-1}\) suffices. Otherwise a \(t\)-eigenvector has both signs. Choose one connected component from each strict sign support. Each has radius at least \(t\): restricting the eigenvector to that component and taking absolute values gives \(A_H|y|\ge t|y|\) coordinatewise.

If both components are noncomplete, their negative energies sum to at least \(2t+1\). If one is a clique of radius \(b\), it contributes \(b\ge t\). For a noncomplete opposite component of chromatic number \(k>b\), its contribution is at least \(k\ge b+1\); for \(k\le b\), it is at least \(2t-k+1\). Either way the sum reaches \(2t+1\). Two unequal cliques also suffice because their radii are distinct integers at least \(t\).

For two equal \(K_a\)’s, if any vertices remain, connectedness supplies an outside vertex adjacent to at least one clique. Adding it to that clique gives either \(K_{a+1}\) or a noncomplete graph of chromatic number \(a\). Either contributes at least \(a\), while the untouched clique contributes \(a-1\). Thus \(S_-(G)\ge2a-1\ge2t+1\). In all cases so far with \(t>0\), the trace gives
\[
2m\ge L^2+t^2+S_-(G)\ge L^2+(t+1)^2\ge2L(t+1),
\]
and the paper’s \(LR\ge m\) finishes the proof.

**Remaining case: two equal spanning cliques.** Let \(q\) be the number of cross edges and \(M=a^2-q\). The complement is bipartite with an off-diagonal block \(B\) containing \(M\) ones. Restricting \(A+I=J-\bar A\) to \(\mathbf1^\perp\) in the min–max bound gives
\[
t+1\le\|B\|_2\le\|B\|_F=\sqrt M.
\]
For \(a=2\), connectedness gives \(M\le3\), and \(R\ge\sqrt3\). For \(a\ge3\), put \(d_0=a-1\) and \(h_v=d_0^{-1/2}-d_v^{-1/2}\ge0\). The edge-sum definition of \(R\) gives
\[
2a-2R=\sum_{uv\in E}(h_u-h_v)^2
 \le\sum_v d_vh_v^2
 =\sum_v\bigl(\sqrt{d_v/d_0}-1\bigr)^2
 \le\frac{2q}{3(a-1)}\le\frac qa .
\]
The penultimate inequality uses \((y-1)^2\le(y^2-1)/3\) for \(1\le y\le2\), and \(\sum_v(d_v-d_0)=2q\). Consequently \(R\ge a-q/(2a)\ge\sqrt{a^2-q}\ge t+1\), closing the only case not covered by the negative-energy certificate.
