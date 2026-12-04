I do not know a proof of `answer_P` or `answer_notP`. From memory, the Lang–Plaut problem remains open. Of the three attacks, **the bounded-exponent abelian case does close**: the proposed subgroup argument, followed by an ultrametric embedding, gives explicit bounds independent of group size. The squared-distance attack also closes for a one-dimensional chart. Neither result settles `P`.

### Established results relevant to the endpoint

- **Assouad’s embedding theorem** gives a finite-dimensional bi-Lipschitz embedding of \((X,d^\alpha)\) for every doubling \(X\) and \(0<\alpha<1\). Naor–Neiman showed that the dimension can be kept independent of \(\alpha\) as \(\alpha\uparrow1\); the distortion bound does **not** stay uniform. Thus taking a limit does not give `answer_P`.
- **Gottlieb–Krauthgamer, *A nonlinear approach to dimension reduction*,** is especially relevant to Hilbert subsets. Their results include dimension reduction at a prescribed distance scale and near-isometric embeddings for snowflakes of doubling Euclidean subsets. The missing step is preserving the original distances at *all* scales with one map. Johnson–Lindenstrauss handles all scales on \(n\) points, but its dimension bound depends on \(n\).
- **Lafforgue–Naor** constructed an inherently infinite-dimensional doubling subset of \(L_p\) for \(p>2\). This is a genuine negative result for neighboring ambient spaces, not for Hilbert space. Even in Hilbert space, **linear** dimension reduction is too much to ask: \(\{0\}\cup\{2^{-j}e_j:j\ge1\}\) embeds into the line by \(2^{-j}e_j\mapsto2^{-j}\) with distortion at most \(\sqrt5\), but every bounded linear map \(T\) into finite dimensions has \(\|Te_j\|\to0\).

### 1. Squared-distance charts: a rank criterion and a solved special case

The relevant classical result is **Schoenberg’s criterion**: a finite squared-distance matrix is Euclidean exactly when its pinned Gram matrix is positive semidefinite; the rank of that Gram matrix is the least realization dimension.

For the proposed factorization, put \(s=\|u\|^2,\ t=\|v\|^2,\ h=\langle u,v\rangle\). The difference of the two feature inner products is
\[
K(u,v)=\langle p(u),p(v)\rangle-\langle n(u),n(v)\rangle
      =2(s+t)h-st-2h^2.
\]
Since \(K(u,u)=s^2\), the difference of squared feature distances is \((s+t-2h)^2=\|u-v\|^4\). After pinning, the Gram matrix therefore has **positive index at most \(m\)**: its positive term comes from \(p\in\mathbb R^m\). Consequently, **if the quartic matrix itself is conditionally negative definite, then the squared chart distances embed isometrically into \(\mathbb R^m\)**. No further rank reduction is needed in that case.

The Hilbert promise does not imply this positivity. On \(0,1,2\), even the Hilbert metric \(d(i,j)=|i-j|\) satisfies \(d\le |i-j|^2\le2d\), yet the quartic Gram matrix pinned at zero is \(\left(\begin{smallmatrix}1&8\\8&16\end{smallmatrix}\right)\), of determinant \(-48\). What is needed is a *comparable* low-rank Euclidean distance matrix, not positivity of this particular one.

**For \(m=1\), there is a direct repair.** Order the finite chart \(u_1<\cdots<u_n\) and set \(F(i)=\sum_{h<i}(u_{h+1}-u_h)^2\). For \(i<j\),
\[
d(i,j)\le\sum_{h=i}^{j-1}d(h,h+1)
\le F(j)-F(i)
\le (u_j-u_i)^2
\le Ld(i,j).
\]
Thus a one-dimensional half-snowflake chart yields a one-dimensional embedding of the **original** metric, without even using the Hilbert promise. The useful ingredient is the order: consecutive gaps telescope before squaring for the upper bound, while the metric triangle inequality gives the lower bound.

### 2. Routed demands: the right duality and a scale obstruction

The relevant tools are **finite Kantorovich–Rubinstein duality** and the **Lipschitz \(1\)-summing inequality** of Farmer–Johnson. For a finite metric space with at least two points, the reciprocal of the proposed \(\min_w M\) is precisely the Lipschitz \(1\)-summing norm of its identity: the numerator in that inequality is \(\sum w_{xy}d(x,y)\), and the denominator is the supremum of \(\sum w_{xy}|g(x)-g(y)|\) over real \(1\)-Lipschitz \(g\).

The order LP works as stated. For each fixed orientation, transport duality identifies the supremum of the *signed* demand functional with minimum routing cost for its divergence. Maximizing over total orders recovers the absolute-value functional because each potential has a sorting order. On the square, each orientation of the two diagonals allows the two sources to be matched to the two sinks along unit sides. With weights \(1/(2\sqrt2)\), this gives \(M\le1/\sqrt2\); projection onto a coordinate attains equality.

Two useful bounds for a recursive search:

- A dimension-\(k\), distortion-\(D\) embedding actually implies **\(M\ge1/(D\sqrt{2k})\)** for \(k\ge1\). Project onto a random sign vector divided by \(\sqrt{k}\), normalize by the embedding’s upper Lipschitz constant, and apply the real Khintchine inequality to each demand difference.
- **A bad certificate must spread its normalized demand mass across scales.** At any one octave \([r,2r]\), take an \(r/8\)-net and independently retain each net point with probability \(1/2\). For each pair in the octave, there is probability at least \(c(b)>0\) of retaining a net point within \(r/8\) of the first endpoint and none within \(r/2\) of the second: the two requirements are disjoint, and doubling bounds the number of exclusions. Distance to the retained set, truncated at \(r/2\) (constant \(r/2\) if empty), then separates the pair by at least \(3r/8\). Averaging bounds \(M\) below by a \(b\)-dependent constant times that octave’s normalized demand mass. Thus repeating the square gadget at a single scale cannot drive \(M\) to zero.

### 3. Bounded-exponent abelian groups: an explicit bound

Write \(A=B_d(0,r)\) and discard covering translates \(c+A\) that miss \(B_d(0,2r)\). Then \(d(c,0)<3r\) for each remaining center, and \(A+A\subseteq C+A\). Induction gives \(nA\subseteq(n-1)C+A\). Since \(A\) is symmetric and contains zero, and coefficients in \(\langle C\rangle\) can be reduced modulo \(q\),
\[
\langle A\rangle\subseteq B_d(0,Kr),\qquad K=1+3(q-1)b.
\]
For the chain ultrametric \(\rho\), a chain with largest step \(t\) has displacement in \(\langle B_d(0,t+\varepsilon)\rangle\) for every \(\varepsilon>0\). Hence **\(\rho\le d\le K\rho\)**. The \(\varepsilon\) handles the formal statement’s open-ball convention.

At this point the classical theorem that **doubling ultrametrics embed bi-Lipschitzly into finite-dimensional Euclidean space** suffices. It also follows directly from Assouad: \(\rho^2\) is still a doubling ultrametric, so apply the half-snowflake theorem to it.

For explicit bounds, a closed \(\rho\)-ball of radius \(R\) has at most \(B=b^{\lceil\log_2(16K)\rceil}\) children of radius \(R/4\): representatives lie in a \(d\)-ball of radius \(2KR\) and have pairwise \(d\)-distance \(>R/4\). Label siblings by distinct standard basis vectors in \(\mathbb R^B\), giving the label at a split of radius \(R\) weight \(R\). At the first differing label the difference has norm \(\sqrt2R\); the entire later difference has norm at most \(\sqrt2R/3\). Since \(R/4<\rho(x,y)\le R\) at that split, this gives **dimension \(B\) and distortion at most \(8K\) for \(d\)**. Thus bounded-exponent abelian orbit families with fixed doubling bound cannot be counterexamples, irrespective of how they are realized in Hilbert space.
