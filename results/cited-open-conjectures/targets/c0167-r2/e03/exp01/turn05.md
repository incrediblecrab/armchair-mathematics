REPORT:

No counterexample exists in the proposed class. The exact computation excludes every connected graph with an independent triple and exactly three nonnegative adjacency eigenvalues, including arbitrary asymmetric neighborhoods and unbounded clique-twin multiplicities. It does not settle the conjecture outside this class.

The key to making the search exhaustive is a **five-clique cover**. Label the neighborhood classes into the independent triple by bit masks \(0,\ldots,7\). Negative definiteness of \(C\) on \(\ker B\) makes class \(0\) empty and each other class a clique. For disjoint nonzero masks \(i,j\), every vertex \(w\) of class \(i+j\) is complete to class \(i\) or class \(j\): otherwise two nonneighbors \(u,v\), one from each class, give \(e_u+e_v-e_w\in\ker B\) with quadratic form \(2A_{uv}\ge0\). Put the triple vertices in classes \(1,2,4\), and distribute class \(3\) between \(1\) and \(2\). A class-\(7\) vertex not complete to \(4\) or \(6\) must be complete to both original classes \(3\) and \(1\), so it can join enlarged class \(1\). This leaves at most five cliques.

Write \(L=\lambda_1,\ t=\lambda_2,\ s=\max(\lambda_3,0)\), and \(E=\sum_{i\ge3}(\lambda_i+1)^2\). The within-clique contrast spaces supply at least \(n-5\) orthonormal vectors of Rayleigh quotient \(-1\); convexity of \(x\mapsto\min(x,0)^2\) gives \(\sum_{\lambda_i<0}\lambda_i^2\ge n-5\). A counterexample must have \(2m<L^2+(t+1)^2\), which by the trace identities implies both \(E<n-1-2L\) and \(2t+1>n-5+s^2\). Hence **\(E+s^2<5-2(L-t)\le5\)**. This is a hereditary search filter: under induced extension, interlacing makes \(s\) nondecreasing, and likewise \(E\), by counting the negative eigenvalues of \(A+I\) and its positive eigenvalues after the largest two separately.

The exhaustive search added one vertex with every possible neighborhood, retaining disconnected and triple-free parents as well. True-twin-reduced parents suffice: join distinct closed-neighborhood rows at Hamming distance one. Every coordinate labeling such an edge labels an edge of any spanning forest, so at most \(n-1\) coordinates are unsafe to delete. Spectral rejections used integer characteristic polynomials; rational endpoint checks counted sign changes of \(p(x+r)\), so no rejection depended on floating-point accuracy.

| Reduced order | Parents retained | Connected independent-triple cores retained | Uniform lower bound on \(256\Delta\) for those cores and their clique blow-ups |
|---:|---:|---:|---:|
| 7 | 89 | 76 | 360 |
| 8 | 129 | 110 | 500 |
| 9 | 72 | 53 | 694 |
| 10 | 13 | 4 | 1022 |
| 11 | 0 | 0 | — |

Here \(\Delta=2m-2L(t+1)\). The empty order-11 layer rules out larger reduced cores of a counterexample. At orders \(4,5,6\), all \(1,5,26\) distinct eligible core spectra, respectively, gave uniform \(\Delta>1\).

The multiplicity certificate uses the shifted quotient \(W^{1/2}(A_{\rm core}+I)W^{1/2}\), where \(W\) contains the clique sizes. By min–max, its positive roots can only increase and its negative roots can only decrease relative to the core; additional twin modes have adjacency eigenvalue \(-1\). In the identity
\[
\Delta=(L-t)(L-t-1)+\sum_{i\ge3}\lambda_i(\lambda_i+1),
\]
the gap term costs at most \(1/4\), each core root in \((-1,0)\) costs at most \(1/4\), and roots below \(-1\) retain at least their certified positive contribution. Thus no target passed the necessary \(\Delta<0\) filter. Since \(LR\ge m\), this excludes a violation without needing a radical comparison for \(R\).
