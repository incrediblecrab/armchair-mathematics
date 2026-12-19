REPORT:

**The exception list is exact, and it implies that Conjecture 1 is true.** Writing \(M(H)=s^-(H)-\rho(H)-1\), where \(s^-\) is the sum of the squares of the negative adjacency eigenvalues, the only connected noncliques with \(M(H)<0\) are
\[
M(P_3)=1-\sqrt2,\qquad M(K_4-e)=4-\sqrt{17}.
\]
Neither exception produces a counterexample to \(R\ge\lambda_2+1\).

**Reduction to the exact computation.** Put \(k=\chi(H)\). The Ando–Lin bound gives
\[
s^-(H)\ge\max\{2m/k,\rho^2/(k-1)\}.
\]
Since a \(k\)-critical subgraph has minimum degree at least \(k-1\), we have \(\rho\ge k-1\), hence \(s^-\ge\rho\). The stronger \(s^-\ge\rho+1\) follows if \(\rho\ge k\), or if \(\rho<k\) and \(2m\ge k(k+1)\).

If \(k\ge4\) and \(H\) contains no \(K_k\), a \(k\)-critical subgraph has at least \(k+2\) vertices. Indeed, on \(k+1\) vertices, two disjoint nonedges or an independent triple permit a \((k-1)\)-coloring; otherwise all nonedges share an endpoint, leaving a \(K_k\). By Brooks’ theorem some vertex of the critical subgraph has degree at least \(k\). Thus \(2m\ge(k+2)(k-1)+1\), which by parity gives \(2m\ge k(k+1)\). For \(k=3\), the only triangle-free case with \(m<6\) is \(C_5\), with \(s^-=3+\sqrt5>\rho+1=3\).

It therefore suffices to check a marked \(K_k\) with **one to \(k-1\) additional edges**, assuming \(\rho<k\).

| \(k\) | Connected patterns up to marked-clique symmetry | Negative margins | Enclosure of least positive \(10^6M\) |
|---:|---:|---|---:|
| 2 | 1 | \(P_3\) | — |
| 3 | 5 | \(K_4-e\) | \([23850,23851]\) |
| 4 | 18 | none | \([62746,62747]\) |
| 5 | 66 | none | \([193751,193752]\) |

This enumeration is exhaustive: connectivity limits the exterior to \(v\le k-1\) vertices. For each exterior graph on \(v\) vertices, I enumerated multisets of \(k\) exterior-neighbor masks, retained connected extensions within the edge budget, and identified exterior relabelings. For each integer adjacency characteristic polynomial, I isolated every root, with multiplicity, in a rational interval \([a_i,b_i]\) of width at most \(10^{-12}\), in increasing order. The exact lower certificate was \(\sum_i\min(b_i,0)^2-b_n-1\); every nonexception passed it strictly. The two exceptional characteristic polynomials are \(x(x^2-2)\) and \(x(x+1)(x^2-x-4)\).

**Certificate for every \(k\ge6\).** Negative square energy is superadditive over disjoint induced parts: apply scalar Jensen to the convex function \(f(x)=\min(x,0)^2\) in a basis of eigenvectors of the diagonal blocks. If the exterior contains two edges, it contains an induced \(P_3,K_3\), or \(2K_2\), each with \(s^-=2\). Together with \(s^-(K_k)=k-1\), this gives \(s^-(H)\ge k+1>\rho+1\).

For an exterior vertex with \(r\) clique neighbors, the Schur complement of the clique block in \(A+yI\) gives a least eigenvalue below \(-y\), for \(y>1\), whenever
\[
F(r,y)=(r-y(y-1))(k-1+y)-r^2>0.
\]
Writing \(h=k-6\), the exact endpoint certificates are
\[
\begin{aligned}
3375F(2,26/15)&=2460h+3064,\\
3375F(k-1,26/15)&=1560h+364,\\
3375F(1,23/15)&=615h+643.
\end{aligned}
\]
Concavity in \(r\) covers every \(2\le r\le k-1\). Interlacing with \(K_k\) gives at least \(k-1\) eigenvalues at most \(-1\), so in this case \(s^->k-2+(26/15)^2>k+1\).

It remains that every exterior vertex has at most one clique neighbor and the exterior has at most one edge. Let \(q\le k-1\) count cross edges, and let \(U,S\) be the maximum and sum of the clique Perron coordinates. The maximum exterior coordinate is at most \(U/(\rho-1)\). Summing the clique Perron equations, and then using the equation at its maximum, gives
\[
(\rho-k+1)S\le\frac{qU}{\rho-1},\qquad
(\rho+1)U\le S+\frac{qU}{\rho-1}.
\]
Consequently
\[
\rho-k+1\le\frac{q}{\rho^2-1-q}
\le\frac{k-1}{k(k-2)-(k-1)}<\frac13.
\]
Connectivity supplies a vertex with \(r=1\), so the third Schur certificate gives \(s^->k-2+(23/15)^2>k+1/3>\rho+1\). This finishes the exception-list proof.

**Why this settles the paper’s conjecture.** Let \(t=\lambda_2(G)>0\); for \(t\le0\), \(R\ge\sqrt{n-1}\ge1\) suffices. A \(t\)-eigenvector has both signs. Take one connected positive component and one connected negative component. Each has spectral radius at least \(t\): restricting the eigenvector equation to that component gives \(A_C|v_C|\ge t|v_C|\). Grow these two connected sets to a partition \(H,J\) by attaching unassigned neighboring vertices. Neither radius decreases.

If either part is a nonexceptional nonclique, superadditivity gives
\[
s^-(G)\ge s^-(H)+s^-(J)\ge\rho(H)+\rho(J)+1\ge2t+1.
\]
Two exceptional parts also suffice: their individual surpluses \(s^--\rho\) are \(2-\sqrt2\) and \(5-\sqrt{17}\), both greater than \(1/2\). For an exception \(E\) paired with a clique of integer radius \(\ell\), the required slack is
\[
s^-(E)+\ell-2\min(\rho(E),\ell)-1=M(E)+|\rho(E)-\ell|.
\]
Its minimum over \(\ell\) is \(0\) for \(P_3\) and \((13-3\sqrt{17})/2>0\) for the diamond. If both parts are cliques, the two-clique result in the research log applies directly.

Thus in every case not already covered by that result, the adjacency trace identity gives
\[
2m\ge\lambda_1^2+t^2+s^-(G)
   \ge\lambda_1^2+(t+1)^2
   \ge2\lambda_1(t+1).
\]
The paper’s Theorem 2 now yields \(R\ge m/\lambda_1\ge\lambda_2+1\).
