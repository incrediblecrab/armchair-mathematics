REPORT:

**Conjecture 1 is true.** The proposed packing argument proves the stronger inequality \(m\ge \lambda_1(\lambda_2+1)\). The key point is that the tree transversal costs at most two **twin classes** per packed path, regardless of how many vertices those classes contain.

**Spectral certificate.** Write \(L=\lambda_1\), \(t=\lambda_2\). If \(t\le0\), then \(m\ge\Delta\ge L\ge L(t+1)\). Assume \(t>0\). With \(k\) and \(F\) as in the hypothesis, the trace identities give
\[
2(m-L(t+1))
=(L-t)(L-t-1)+\sum_{j\ge3}\lambda_j(\lambda_j+1)
\ge F(G)-\frac{k+1}{4}. \tag{1}
\]
The disjoint-subgraph bound is valid even with edges between the subgraphs: for each unit adjacency eigenvector \(v\) of an induced subgraph, extended by zero, scalar Jensen gives \(v^\top f(A)v\ge f(v^\top Av)\). These vectors are orthonormal across disjoint subgraphs, and \(f(A)\) is positive semidefinite. Thus \(F(G)\ge\sum_i F(H_i)\).

A graph without induced \(P_4,C_4\), or claw has \(k=0\). Indeed, adjacent closed neighborhoods are nested, since incomparable ones yield a \(P_4\) or \(C_4\). Consequently a maximum-degree vertex in each connected component is universal. In a noncomplete component, removing all universal vertices leaves a disconnected graph; claw-freeness forces it to consist of two cliques. The component therefore has all but three eigenvalues supplied by clique contrasts at \(-1\). Of the three remaining eigenvalues, two are nonnegative and one is at most \(-\sqrt2\), by interlacing with an induced \(P_3\).

Now fix an induced \(H\) on \(h\) vertices and maximally pack \(p\) disjoint \(P_4\)'s, \(C_4\)'s, or claws outside it. Each contributes at least \(1\) to \(F\). Deleting \(H\) and the pack leaves \(k=0\), so interlacing gives \(k(G)\le h+4p\). Hence (1) is at least \(F(H)-(h+1)/4\).

The exact \(F\)-values for the claw, \(C_4,C_5,C_6\) are respectively \(3-\sqrt3,2,2,2\), all above their thresholds. The two closer exclusions also pass:

- The gem has characteristic polynomial \((x^2+x-1)(x^3-x^2-5x-2)\). The negative quadratic root contributes \(1\); the cubic changes sign from \(-4\) at \(-2\) to \(37/125\) at \(-7/5\). Thus \(F>1+14/25>6/4\).
- For \(P_6\), the characteristic polynomial factors as \((x^3-x^2-2x+1)(x^3+x^2-2x-1)\). The first factor changes sign on \((a,2)\), the second on \((b,3/2)\), where \(a=18019/10000\), \(b=12469/10000\). By spectral symmetry,
  \[
  F(P_6)>a(a-1)+b(b-1)=\frac{175280322}{10^8}>\frac74.
  \]

**Structure of a survivor.** A remaining graph is chordal: longer induced cycles contain \(P_6\). Its true-twin quotient \(Q\) is an induced representative subgraph and has no true twins. In any diamond in \(Q\), some outside vertex must therefore distinguish the two centers. According as it sees zero, one, or both tips, it produces a claw, gem, or induced \(C_4\). Thus \(Q\) is diamond-free.

Every block of \(Q\) is a clique. To see why, split any cycle of length at least four along a chord. Inductively the two smaller cycles span cliques; a missing edge across them would form a diamond with the chord endpoints. Hence every cycle spans a clique, and any two vertices in a 2-connected block lie on a common cycle. Claw-freeness also puts each vertex in at most two blocks. In the block-cut tree, suppress each cut vertex to an edge between its two blocks, and attach one leaf edge for each non-cut vertex at its block. The resulting tree \(T\) has \(Q=L(T)\); for a singleton quotient take \(T=K_2\).

**Packing certificate.** Induced \(P_4\)'s in \(Q\) are exactly four-edge paths in \(T\). Root \(T\) and select a remaining path \(P\) whose highest vertex \(u\) is deepest. If another remaining path shares an edge of \(P\), its highest vertex and \(u\) are both ancestors of the lower endpoint of that edge. By the depth choice, its highest vertex is \(u\) or an ancestor of \(u\). It therefore uses the first edge of \(P\) from \(u\) toward the shared edge. There are at most two such first edges. Recording them and discarding all paths sharing an edge with \(P\) gives, after \(s\) selections, an edge transversal of size at most \(2s\) and \(s\) edge-disjoint paths.

Deleting the corresponding twin classes destroys every induced \(P_4\) in \(G\): a \(P_4\) cannot use two true twins, so it projects to a \(P_4\) in \(Q\). The residue still has no claw or \(C_4\), hence has \(k=0\). On normalized class indicators the adjacency matrix compresses to a symmetric matrix; all omitted contrast modes equal \(-1\). Deleting a whole class deletes just one principal coordinate of this matrix. Interlacing now gives \(k(G)\le2s\). Meanwhile the selected paths lift to vertex-disjoint induced \(P_4\)'s, so \(F(G)\ge s\). For \(s\ge1\), (1) yields
\[
2(m-L(t+1))\ge s-\frac{2s+1}{4}=\frac{2s-1}{4}>0.
\]
For \(s=0\), \(k=0\); since \(t>0\), \(G\) is noncomplete and contains an induced \(P_3\), giving \(F(G)\ge2-\sqrt2>1/4\). This finishes the proof, since the paper's \(LR\ge m\) implies \(R\ge t+1\).

As an exact check on the structural step, subdivide each edge of \(K_{1,3}\) once. Its three four-edge paths pairwise share edges, but no edge hits all three: the packing number is \(1\) and the transversal number is \(2\). Its line graph is a triangle with one pendant per vertex, with \(R=1+\sqrt3\) and characteristic polynomial \((x^2-2x-1)(x^2+x-1)^2\). Thus the factor two in the transversal argument is genuinely needed; it is not a gap in the proof.
