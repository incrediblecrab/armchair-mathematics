REPORT:

**Packed deletion minimizes the distance spectral radius for every perfect tree and every number of bottom-leaf deletions.** Equality holds only for deletion sets equivalent to the packed set by a rooted tree automorphism. Thus no rearrangement confined to the last level can counterexample the paper’s conjecture. Trees differing at earlier levels remain outside this result.

**Exact computation.** Exhausting the rooted symmetry classes, using \(x=D^{32}\mathbf1\) and exact bounds \(\min_i(Dx)_i/x_i\le\rho\le\max_i(Dx)_i/x_i\), gave:

| \((\Delta,\text{height})\) | Nonpacked classes | Certified interval for smallest nonpacked-minus-packed gap |
|---|---:|---:|
| \((3,3)\) | 43 | \([0.27409899,0.27409900]\) |
| \((3,4)\) | 1,746 | \([0.11957989,0.11957990]\) |
| \((4,3)\) | 8,818 | \([0.09264085,0.09264086]\) |

For a reproducible three-vacancy example, take the height-three subcubic tree. Record in each root branch the surviving child counts of its two depth-two vertices. The packed survivor is \(C=((0,1),(2,2),(2,2))\); the closest nonpacked survivor is \(((0,2),(1,2),(2,2))\). Already \(x=D^2\mathbf1\) certifies, simultaneously for all three nonpacked classes \(T\),
\[
\rho(C)\le \frac{199456}{2891}<\frac{104888}{1515}\le\rho(T).
\]

**Proof for all heights.** Let \(B\) be the bottom level of a perfect tree \(F\), and \(P\) its first \(m\) leaves in recursive left-to-right order. Put \(D=D(F)\), \(z=\rho(F-P)\), and \(R=(zI-D)^{-1}\). Omit the trivial cases \(m=0,|B|\). Deleting leaves preserves distances between survivors, so their distance matrix is a principal submatrix and \(0<z<\rho(F)\).

Write \(N=|V(F)|\), \(L\) for the Laplacian, and \(\tau_v=2-\deg(v)\). The identities \(LD=\tau\mathbf1^\top-2I\) and \(D\tau=(N-1)\mathbf1\) give
\[
D^{-1}=-L/2+\frac{\tau\tau^\top}{2(N-1)}.
\]
The second identity follows by summing distances edge by edge: on either side of any cut edge, the sum of \(\tau\) is one. The inverse formula shows that \(D\) has only one positive eigenvalue. In particular \(R\) exists and \(I-zD^{-1}\) is positive definite.

Set \(G=(2I+zL)^{-1}\), \(\alpha=z/(N-1)\), and \(K=I_B-zR[B]\), where brackets denote principal restriction. Rank-one inversion gives
\[
K=[(I-zD^{-1})^{-1}][B]
 =2G[B]+\frac{2\alpha}{1-\alpha\tau^\top G\tau}
       (G\tau)_B(G\tau)_B^\top .
\]
The denominator is positive by the positive definiteness just established. By leaf symmetry, the second term is a nonnegative constant matrix.

**Kernel ordering.** Fix a leaf \(x\) and let \(g=Ge_x\). At any ancestor of \(x\), reflect the child subtree \(A\) containing \(x\) onto a sibling subtree. For this reflection \(\sigma\), the difference \(g-g\circ\sigma\) on \(A\) has zero boundary value at the parent and satisfies \((2I+zL)(g-g\circ\sigma)=e_x\) there. The Dirichlet minimum principle gives strict positivity throughout \(A\). Thus every leaf in \(A\) has larger \(g\)-value than its reflected leaf. By symmetry, \(K_{xy}\) depends only on the depth \(d\) of the lowest common ancestor, and its values satisfy \(0<k_0<\cdots<k_h\), including the diagonal at \(d=h\).

Consequently, with \(k_{-1}=0\) and \(B_v\) the bottom leaves below \(v\),
\[
w^\top Kw=\sum_{d=0}^{h}(k_d-k_{d-1})
 \sum_{\operatorname{depth}(v)=d}\left(\sum_{i\in B_v}w_i\right)^2 .
\]
Sorting nonnegative weights in decreasing leaf order maximizes every depth sum **simultaneously**: for blocks of size \(s\), the \(j\) largest block sums together cannot exceed the sum of the \(js\) largest weights, and the sorted placement attains that bound. Apply this majorization to the positive top eigenvector of \(K[S]\), padded by zeros, for any \(m\)-leaf set \(S\). Sorting places its support on \(P\), so \(\lambda_{\max}(K[S])\le\lambda_{\max}(K[P])\). Equality requires the same sorted block sums at every depth. Since all \(m\) support weights are positive, this requires \(\lfloor m/s\rfloor\) full blocks and at most one partial block at each depth, precisely the packed pattern up to subtree permutations.

**Complementary-minor sign.** Jacobi’s identity gives \(\det R[P]=0\) because \(z=\rho(F-P)\). Since \(R\) has one negative eigenvalue and all others positive, interlacing makes this singular restriction positive semidefinite. Hence \(\lambda_{\max}(K[P])=1\). Rearrangement now gives \(R[S]=(I-K[S])/z\succeq0\), and therefore
\[
\det(zI-D(F-S))=\det(zI-D)\det R[S]\le0 .
\]
This excludes \(\rho(F-S)<z\). For a nonpacked \(S\) the rearrangement is strict, so the determinant is negative and \(\rho(F-S)>z\).
