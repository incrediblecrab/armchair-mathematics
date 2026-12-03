REPORT:

**No counterexample exists: the local bounds hold, and they imply \(m\ge \lambda_1(\lambda_2+1)\) with a finite exact computation.** The paper’s inequality \(\lambda_1R\ge m\) then gives \(R\ge\lambda_2+1\). The finite step checks 150 reduced graph extensions through order seven; the argument below explains why this covers all orders.

**Local bounds.** Write \(q=\chi(H)\), \(r=\lambda_1(H)\), and \(b=\sum_{\lambda_i<0}\lambda_i^2\). Stanley, Ando–Lin, and \(q\le r+1\) give
\[
r(r+1)\le 2e\le qb\le(r+1)b.
\]
Thus \(b\ge r\), with equality for cliques. Assume \(b<r+1\); then \(r<q\), \(b<q+1\), and \(2e<q(q+1)\). For \(q=2\), bipartite symmetry gives \(b=e\) and \(r\le\sqrt e\). At \(e=2\) the graph is \(P_3\), with \(b-r=2-\sqrt2>1/2\); at \(e\ge3\), \(b-r\ge3-\sqrt3>1\).

For \(q\ge3\), suppose \(H\) contains no \(K_q\). A \(q\)-critical subgraph has minimum degree \(q-1\) and at least \(q+2\) vertices: on \(q+1\) vertices its missing edges would form a matching, and two missing edges save two colors, while at most one leaves a \(K_q\). The even edge budget \(2e\le q(q+1)-2=(q+2)(q-1)\) forces equality throughout. Thus \(H\) itself is \((q-1)\)-regular on \(q+2\) vertices. Brooks’ theorem leaves only \(C_5\), but \(b(C_5)=3+\sqrt5>q+1\).

Fix a \(K_q\). Its exterior has at most one edge: two disjoint edges give \(b\ge2\) on the exterior by pinching, and two incident edges induce \(P_3\) or \(K_3\), also giving \(b\ge2\). Pinching against the clique would then give \(b(H)\ge q+1\). Here pinching follows by applying scalar Jensen to \(\min(x,0)^2\) in an eigenbasis of the diagonal blocks.

For independent exterior vertices touching the clique, compress onto those vertices and the clique contrast space. The diagonal blocks are \(0,-I\). Each squared singular value \(z\) of the projected incidence contributes, above the baseline \(q-1\),
\[
F(z)=z+\frac{\sqrt{1+4z}-1}{2}.
\]
A vertex touching \(d\) clique vertices contributes \(d(q-d)/q\ge1-1/q\) to \(\sum z\), since \(1\le d<q\). Concavity and \(F(0)=0\) give \(\sum F(z)\ge F(\sum z)\). The exact margins are
\[
F(4/3)-2=\frac{\sqrt{57}-7}{6}>0,\qquad
F(2/3)-\frac{13}{12}=\frac{2\sqrt{33}-11}{12}>0.
\]
The first excludes two nonadjacent exterior vertices touching the clique. By connectedness, every exterior component touches it, so the exterior is empty, \(K_1\), or \(K_2\). This proves the full-unit bound unless \(H\) is partitionable into two cliques. For a nonempty exterior the second margin gives \(b>q+1/12\), whereas \(b<r+1/2\) would give \(b^2-1/4<r(r+1)\le qb\), impossible for \(q\ge3\). This proves the half-unit bound as well.

**Reduction to a finite certificate.** Put \(L=\lambda_1,\ t=\lambda_2,\ g=L-t,\ \Delta=2m-2L(t+1)\). Complete graphs are immediate; otherwise \(t\ge0\). On each strict sign component of a \(t\)-eigenvector, the absolute-value restriction has Rayleigh quotient at least \(t\). Choose one component of each sign and grow them to a connected bipartition. Neither radius decreases. Writing \(S=\sum_{i\ge3}\max(\lambda_i,0)^2\), the exact identity
\[
\Delta=(g-1)^2+b(G)+S-2t-1
\]
shows that \(\Delta<0\) requires \(b(G)<2t+1\). Pinching and the local bounds now force one side to be a clique and the other to be partitionable into at most two cliques.

Consequently \(G\) has a partition into \(c\le3\) cliques, giving \(b(G)\ge n-c\) by pinching. Substitution into \(E=\sum_{i\ge3}(\lambda_i+1)^2\) yields
\[
E+S\le c+2\Delta-\tfrac32-2(g-\tfrac12)^2<\tfrac32.
\]
This cutoff is hereditary by interlacing: count positive shifted roots after the first two from the top, and negative shifted roots from the bottom. No negative shifted root is lost because \(\lambda_2\ge-1\).

**Exact enumeration.** Collapse each class of identical closed neighborhoods to one vertex. Every reduced graph has a reduced one-vertex deletion: join closed-neighborhood rows at Hamming distance one and label each edge by its differing coordinate. Every label occurs in a spanning forest, since the path between the edge’s endpoints must change that coordinate. Thus at most \(n-1\) coordinates are labels; deleting an unlabelled coordinate and its vertex leaves distinct rows.

Starting from the empty graph, I extended every retained representative by every neighborhood, including disconnected parents. For descending rational root intervals \([a_i,u_i]\) of the integer characteristic polynomial, isolated to width at most \(1/2048\), the rejection test was
\[
\sum_{i\ge3}\bigl(\max(a_i+1,-u_i-1,0)^2+\max(a_i,0)^2\bigr)\ \ge\ 3/2.
\]
Thus no graph was rejected on an upper estimate.

| Order | Reduced extensions tested | Retained up to isomorphism | Minimum \(\lfloor256\,\Delta_{\rm LB}\rfloor\), connected noncomplete cores |
|---:|---:|---:|---:|
| 1 | 1 | 1 | — |
| 2 | 1 | 1 | — |
| 3 | 2 | 2 | 85 |
| 4 | 10 | 2 | 127 |
| 5 | 24 | 2 | 292 |
| 6 | 54 | 1 | 417 |
| 7 | 58 | 0 | — |

The last column covers **every clique multiplicity**, not just the listed cores. For core adjacency \(A\) and multiplicity diagonal \(W\ge I\), the shifted blow-up spectrum is that of \(W^{1/2}(A+I)W^{1/2}\) plus zeros. By min–max its positive and negative roots move outward on their respective sides. In
\[
\Delta=g(g-1)+\sum_{i\ge3}\lambda_i(\lambda_i+1),
\]
I charged \(-1/4\) for the gap, used \(u_i(u_i+1)\) for \(u_i\le-1\), \(a_i(a_i+1)\) for \(a_i\ge0\), and \(-1/4\) for every other tail interval. Added twin modes contribute zero. Every resulting lower bound is positive, and the empty seventh order precludes larger reduced cores.

The independent audit of the older three-nonnegative-root search **reproduced its exclusion, but not its reported counts**. At orders \(7,8,9,10\), the exact cutoff-5 rerun retained \(86,104,48,11\) parents, including \(73,87,31,2\) connected independent-triple cores. Their minimum certified floors of \(256\Delta\) were \(618,798,1051,1324\); order 11 was empty. The proof above does not depend on that older enumeration.
